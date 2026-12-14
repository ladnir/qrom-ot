import QromOT.Efficiency.Oracle.Gate.Dispatch
import QromOT.Efficiency.Reduction.Direct
import QromOT.Global.Authenticated.Queries

/-! # Bounded-workspace sender reduction with adaptive programmed entries -/
noncomputable section
namespace QromOT.BatchOT.Global.CertifiedFixed
open Cslib Cslib.Quantum Cslib.Crypto Cslib.Crypto.Protocols.UC Cslib.Crypto.Protocols.UC.Quantum
open QromOT.BatchOTq QromOT.BatchOT.FS QromOT.BatchOT.FS.KeyMemory
open AuthenticatedLayout AuthReceiverReplay SessionRouting CertifiedHash
open AuthReceiverReplayCaller (LocalL LocalR)
open Cslib.Crypto.Protocols.UC.GlobalPort (Stamped Caller)
open Cslib.Crypto.Protocols.UC.ProgrammableRO (Position Writes)

set_option backward.isDefEq.respectTransparency false

variable {P : Params} {Sid : Type} [Session Sid] [DecidableEq Sid] {s : ℕ}

open CertifiedGate
open AuthReceiverReplayCaller (writeCost)
open AuthenticatedAbsorb (direct)

set_option maxHeartbeats 1200000

variable [Nonempty P.Seed] [Nonempty P.OutSeed]
variable {W Ref : Type} [Wires W] [Fintype Ref] [DecidableEq Ref]

abbrev SenderPlan (P : Params) (Sid : Type) [Session Sid] :=
  DirectState P Sid → Plan (A P Sid) (B P)

/-- The classical controller receives its table as a function. A word
implementation need only evaluate the cells used by this activation. -/
def senderWith (sid : Sid) (keyS : ProbComp P.KeyCoins) (κ : ℕ)
    (tables : Coins P → Sid → FixedTables.Tables P)
    (D : SenderPlan P Sid) (b : ℕ) :
    QMachine (Fin b) (fun _ : Empty => Empty) OracleSpec.empty
      (Sum.elim (LocalL P κ) (Stamped (Position Sid 2) (SetupL P Sid 0)))
        (LocalR P ⊕ₒ Stamped (Position Sid 2) (SetupR P)) where
  State := DirectState P Sid
  init := (fun d => ((d,d.initial), [])) <$> Coins.sample keyS
  handle
    | .inl (.inl (i,x)) => fun ((d,m), cache) =>
      let r := partyCall i x m
      pure (r.1, (d,r.2), cache)
    | .inl (.inr (.inl _)) => fun st => pure (.inl none, st)
    | .inl (.inr (.inr q)) => fun ((d,m), cache) =>
      let t := tables d sid
      let v : View P := ((t.main,t.bind), ⟨t.first,t.challenge⟩,m)
      let r := advance v (ReceiverPublicCaller.toClassical q).native
      pure (.inr r.1, (d,r.2), cache)
    | .inr (_, .eval) => fun st => do
      (D st).issue b
      pure ((), st)
    | .inr (c, .program w) => fun ((d,m), cache) =>
      let r := directProgram sid (Programmable.answer (GlobalLayout.layout P Sid)
        {tables := tables d}) c w cache
      pure (r.1, (d,m), r.2)

def senderClean (sidCode : Sid ↪ BitString s) (C : Codecs P)
    (sid : Sid) (keyS : ProbComp P.KeyCoins) {k : Bool → ℕ} (seeds : DomainSeed sidCode C k)
    (ch : CorruptSender.Lattice.Challenge P) (κ : ℕ) (D : SenderPlan P Sid) (b : ℕ) :=
  senderWith sid keyS κ (directTables sidCode C sid seeds ch) D b

omit [Nonempty P.Seed] [Nonempty P.OutSeed] in
theorem directProgram_length (sid : Sid) (base : Word (A P Sid) → Word (B P))
    (c : Caller (Position Sid 2)) (w : Writes (Value (P := P))) (cache : Cache P Sid) :
    (directProgram sid base c w cache).2.length ≤ cache.length + w.length := by
  rcases c with _ | _ | ⟨v, _ | _⟩ <;> simp [directProgram]
  split <;> simp [deltaBatch,Nat.add_comm]

/-- The budget on submitted rows suffices even for repeated addresses,
discarded writes and adaptive mixed queries. No test for a well-formed
caller or restriction on its quantum workspace is needed. -/
theorem senderClean_run (sidCode : Sid ↪ BitString s) (C : Codecs P)
    (sid : Sid) (keyS : ProbComp P.KeyCoins) {k : Bool → ℕ} (seeds : DomainSeed sidCode C k)
    (ch : CorruptSender.Lattice.Challenge P) (κ : ℕ) (D : SenderPlan P Sid) (b limit : ℕ)
    (ok : ∀ st : DirectState P Sid, st.2.length ≤ limit →
      (D st).impl (directReply sidCode C sid seeds ch st) b)
    {α : Type} {Y : ProbOracleComp (QPorts W
      (Sum.elim (LocalL P κ) (Stamped (Position Sid 2) (SetupL P Sid 0)))
      (LocalR P ⊕ₒ Stamped (Position Sid 2) (SetupR P))) α}
    (hY : OracleComp.IsCostBounded (portCost (direct (writeCost (P := P)))) Y limit)
    (ρ : Device W Ref) :
    (senderClean sidCode C sid keyS seeds ch κ D b).run Y ρ =
    (senderDirectMachine sidCode C sid keyS seeds ch κ).run Y ρ := by
  let M := senderDirectMachine sidCode C sid keyS seeds ch κ
  let N := senderClean sidCode C sid keyS seeds ch κ D b
  refine run_pad M N (fun x => x) (PMF.map_id _).symm _
    (fun x : DirectState P Sid => x.2.length) limit ?_ ?_ ?_ hY ρ
  · change ∀ x ∈ (ProbComp.eval ((fun d : Coins P => ((d,d.initial), ([] : Cache P Sid))) <$>
      Coins.sample keyS)).support, _
    rw [ProbComp.eval_map, PMF.support_map]
    rintro x ⟨y,_,rfl⟩
    rfl
  · rintro ((⟨i,y⟩ | _ | q) | ⟨origin, req⟩) e ⟨⟨d,m⟩,cache⟩ t ht
    · exact pad_pure M N _ _ e _ _ _ t rfl rfl
    · exact pad_pure M N _ _ e _ _ _ t rfl rfl
    · exact pad_pure M N _ _ e _ _ _ t rfl rfl
    · cases req with
      | eval =>
        let st : DirectState P Sid := ((d,m),cache)
        have hc := ok st (Nat.le_trans (Nat.le_add_right _ _) ht)
        have hg : (N.handle (.inr (origin, .eval))).run st =
            ((D st).issue b >>= fun _ => pure ((),st)) := rfl
        erw [QMachine.closedCall_inr N, hg, Plan.run hc e t, PMF.pure_map,
          ReceiverReal.call_gate M _ e (Function.Embedding.refl _)
            (xorGate (directReply sidCode C sid seeds ch st)) st () t rfl,
          SenderWideFlat.closed_empty, closedHandler_unitary, PMF.pure_map, PMF.pure_map]
        rfl
      | program w => exact pad_pure M N _ _ e _ _ _ t rfl rfl
  · rintro ((⟨i,y⟩ | _ | q) | ⟨origin, req⟩) e ⟨⟨d,m⟩,cache⟩ t ht r hr
    all_goals try
      erw [QMachine.closedCall_inr M] at hr
      simp only [M,senderDirectMachine,StateT.run,ProbOracleComp.simulate_pure,
        ProbOracleComp.runWith_pure,PMF.pure_map,PMF.support_pure,Set.mem_singleton_iff] at hr
      subst r
      exact le_rfl
    cases req with
    | eval =>
      let st : DirectState P Sid := ((d,m),cache)
      erw [ReceiverReal.call_gate M _ e (Function.Embedding.refl _)
        (xorGate (directReply sidCode C sid seeds ch st)) st () t rfl,
        SenderWideFlat.closed_empty, closedHandler_unitary, PMF.pure_map,
        PMF.support_pure,Set.mem_singleton_iff] at hr
      subst r
      exact le_rfl
    | program w =>
      erw [QMachine.closedCall_inr M] at hr
      simp only [M,senderDirectMachine,StateT.run,ProbOracleComp.simulate_pure,
        ProbOracleComp.runWith_pure,PMF.pure_map,PMF.support_pure,Set.mem_singleton_iff] at hr
      subst r
      exact directProgram_length sid _ origin w cache

end QromOT.BatchOT.Global.CertifiedFixed
