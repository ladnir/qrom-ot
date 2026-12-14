import QromOT.Efficiency.Reduction.DirectEval
import QromOT.Global.Sender.WideFlat

namespace QromOT.BatchOT.Global.CertifiedFixed
open Cslib Cslib.Quantum Cslib.Crypto.Protocols.UC Cslib.Crypto.Protocols.UC.Quantum
open QromOT.BatchOTq CorruptSender QromOT.BatchOT.FS QromOT.BatchOT.FS.KeyMemory
open AuthenticatedLayout AuthReceiverReplay SessionRouting CertifiedHash
open AuthReceiverReplayCaller (LocalL LocalR)

set_option backward.isDefEq.respectTransparency false

variable {P : Params} {Sid W Ref : Type} {s : ℕ}
  [Session Sid] [DecidableEq Sid] [Wires W] [Fintype Ref] [DecidableEq Ref]
  [Nonempty P.Seed] [Nonempty P.OutSeed]

noncomputable def directStep (sidCode : Sid ↪ BitString s) (C : Codecs P)
    (sid : Sid) {k : Bool → ℕ} (seeds : DomainSeed sidCode C k)
    (ch : Lattice.Challenge P) :
    ∀ j, (Coins P × Memory P) → PMF (LocalR P j × (Coins P × Memory P))
  | .inl (i,x), (d,m) =>
    let r := partyCall i x m
    PMF.pure (r.1, (d,r.2))
  | .inr (.inl _), st => PMF.pure (.inl none, st)
  | .inr (.inr q), (d,m) =>
    let t := directTables sidCode C sid seeds ch d sid
    let v : KeyMemory.View P := ((t.main,t.bind), ⟨t.first,t.challenge⟩,m)
    let r := advance v (ReceiverPublicCaller.toClassical q).native
    PMF.pure (.inr r.1, (d,r.2))

private def swapRunState (u : DirectState P Sid × DeviceState (Wires.card W) Ref Unit) :
    Cache P Sid × Runtime W Ref (Coins P × Memory P) :=
  (u.1.2, u.1.1, u.2)

set_option maxHeartbeats 2000000 in
/-- The direct QMachine implements the checked effective replay handler on every
state. The eval case uses one native raw XOR. The program case is an exact
classical update computing the original-bank correction. -/
theorem senderDirect_closedCall (sidCode : Sid ↪ BitString s) (C : Codecs P)
    (sid : Sid) (keyS : ProbComp P.KeyCoins) {k : Bool → ℕ} (seeds : DomainSeed sidCode C k)
    (ch : Lattice.Challenge P) (κ : ℕ) (q : _)
    (u : DirectState P Sid × DeviceState (Wires.card W) Ref Unit) :
    ((senderDirectMachine sidCode C sid keyS seeds ch κ).closedCall W Ref q u).map
      (Prod.map id (swapRunState (W := W) (Ref := Ref))) =
    effectiveHandler (L := LocalL P κ) (R := LocalR P) sid
      (fun st => directBase sidCode C sid seeds ch st.1) (directStep sidCode C sid seeds ch) q
        (swapRunState u) := by
  let M := senderDirectMachine sidCode C sid keyS seeds ch κ
  obtain ⟨⟨⟨d,m⟩,cache⟩,ρ⟩ := u
  rcases q with op | ⟨((⟨i,y⟩ | _ | q) | ⟨origin, req⟩),e⟩
  · erw [QMachine.closedCall_inl M, SenderWideFlat.closed_empty, PMF.map_comp]
    rfl
  · erw [QMachine.closedCall_inr M]
    simp only [M, senderDirectMachine, StateT.run, ProbOracleComp.simulate_pure,
      ProbOracleComp.runWith_pure, PMF.pure_map, effectiveHandler, swapRunState, directStep, Prod.map, id_eq]
  · erw [QMachine.closedCall_inr M]
    simp only [M, senderDirectMachine, StateT.run, ProbOracleComp.simulate_pure,
      ProbOracleComp.runWith_pure, PMF.pure_map, effectiveHandler, swapRunState, directStep, Prod.map, id_eq]
  · erw [QMachine.closedCall_inr M]
    simp only [M, senderDirectMachine, StateT.run, ProbOracleComp.simulate_pure,
      ProbOracleComp.runWith_pure, PMF.pure_map, effectiveHandler, swapRunState, directStep, Prod.map, id_eq]
    rfl
  · cases req with
    | eval =>
      let U := xorGate (directReply sidCode C sid seeds ch ((d,m),cache))
      have he : ((M.handle (.inr (origin, .eval))).run ((d,m),cache)) =
          (do WriteExecution.evalOn Function.Embedding.inr U; pure ((),(d,m),cache)) := rfl
      erw [ReceiverReal.call_gate M _ e (Function.Embedding.refl _) U _ () ρ he,
        SenderWideFlat.closed_empty, closedHandler_unitary, PMF.pure_map, PMF.pure_map]
      rfl
    | program w =>
      erw [QMachine.closedCall_inr M]
      rcases origin with _ | _ | ⟨v, _ | _⟩
      · simp [M, senderDirectMachine, directProgram, effectiveHandler, swapRunState,
          StateT.run, ProbOracleComp.simulate_pure, ProbOracleComp.runWith_pure]
      · simp [M, senderDirectMachine, directProgram, effectiveHandler, swapRunState,
          StateT.run, ProbOracleComp.simulate_pure, ProbOracleComp.runWith_pure]
      · by_cases hv : v = sid <;>
          simp [M, senderDirectMachine, directProgram, effectiveHandler, swapRunState,
            StateT.run, hv, ProbOracleComp.simulate_pure, ProbOracleComp.runWith_pure]
      · simp [M, senderDirectMachine, directProgram, effectiveHandler, swapRunState,
          StateT.run, ProbOracleComp.simulate_pure, ProbOracleComp.runWith_pure]

set_option maxHeartbeats 1500000 in
/-- Pointwise law for the adaptive caller at a fixed receiver state. The native
machine and replay interpreter start from the same raw programmed base and an
empty foreign correction cache. -/
theorem senderDirect_replay_run (sidCode : Sid ↪ BitString s) (C : Codecs P)
    (sid : Sid) (keyS : ProbComp P.KeyCoins) {k : Bool → ℕ} (seeds : DomainSeed sidCode C k)
    (ch : Lattice.Challenge P) (κ : ℕ) (d : Coins P) (m : Memory P)
    {α : Type} (Y : ProbOracleComp (WidePorts P Sid W (LocalL P κ) (LocalR P)) α)
    (ρ : DeviceState (Wires.card W) Ref Unit) :
    (ProbOracleComp.runWith (oldHandler
      (fun st => directBase sidCode C sid seeds ch st.1) (directStep sidCode C sid seeds ch))
      (((AuthReceiverReplay.machine (L := LocalL P κ) (R := LocalR P) sid).host W).link Y)
      ((d,m), zeroExtend ρ (A P Sid + B P))).map Prod.fst =
    (ProbOracleComp.runWith ((senderDirectMachine sidCode C sid keyS seeds ch κ).closedCall W Ref)
      Y (((d,m),[]),ρ)).map Prod.fst := by
  rw [run_replay]
  symm
  apply ProbOracleComp.runWith_map_fst_of_invariant _ _
    (swapRunState (W := W) (Ref := Ref)) (fun _ => True) (by intros; trivial)
  · intro q u _
    have hs := senderDirect_closedCall (W := W) (Ref := Ref) sidCode C sid keyS seeds ch κ q u
    exact hs
  · trivial

end QromOT.BatchOT.Global.CertifiedFixed
