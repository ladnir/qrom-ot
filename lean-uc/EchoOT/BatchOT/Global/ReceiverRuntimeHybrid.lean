import EchoOT.BatchOT.Global.ReceiverActivation
import EchoOT.BatchOT.Global.ReceiverRuntimeStock
import EchoOT.BatchOT.Global.ReceiverSimPacket

/-! # The salt-shadow hop at the stateful receiver's native global write

Only direct public queries preceding the first effective key message use a
shadow slice. Its response activation executes the original simulator and
setup, with all internal reads and the trusted install before it releases F4.
Every later call runs on the resulting private memory, OT state and shared
tables. The scheduler may withhold the triggering message indefinitely.
-/
noncomputable section
namespace EchoOT.BatchOT.Global.ReceiverRuntimeHybrid
open Cslib Cslib.Quantum Cslib.Crypto.Protocols.UC Cslib.Crypto.Protocols.UC.Quantum
open EchoOT.BatchOTq Compact Programmable GlobalLayout
open ReceiverRuntime ReceiverRuntimeStock ReceiverActivation

variable {P : Params} {Sid : Type} [Session Sid] [DecidableEq Sid]
variable [Nonempty P.Table] [Nonempty P.Seed] [Nonempty P.Offset] [Nonempty P.Salt] [Nonempty P.OutSalt]

abbrev Env (P : Params) (Sid : Type) [Session Sid] :=
  QGlobalEnvironment 2 (BatchInput P) (OTOutput P.Output) (Schedule P) (Option (FS.Message P))
    (fun _ => PublicLend (addressBits P Sid) (answerBits P)) PublicSpec (fun _ => LP P)
    (ReceiverWrite.ClassicalL (Schedule P))

abbrev core (sid : Sid) (encS : ProbComp P.EncCoins) (κ : ℕ) :=
  publicView (stock sid encS κ)

def family (mem : ReceiverRuntime.Memory P) (ot : BatchState P) (g : State P Sid)
    (n : P.Salt) : StockState P Sid := ((withSalt mem n,ot),g)

def allowed (f : P.Salt → StockState P Sid) (g : State P Sid) : Prop :=
  ∃ mem ot, mem.core.phase = .wait1 ∧ f = family mem ot g

def stop : ((Fin 2 × BatchInput P) ⊕ Schedule P) → StockState P Sid → Bool
  | .inl _,_ => false
  | .inr q,s => (triggerKeys q s.1.1).isSome

theorem prefix_steps (sid : Sid) (encS : ProbComp P.EncCoins) (κ : ℕ) :
    PrefixSteps (core sid encS κ) allowed stop := by
  intro f g hf i
  obtain ⟨mem,ot,hw,rfl⟩ := hf
  rcases i with ⟨i,x⟩ | q
  · right
    by_cases h : i ∈ ({1} : Finset (Fin 2))
    · refine ⟨none,family mem ot g,⟨mem,ot,hw,rfl⟩,fun n => ⟨rfl,?_⟩⟩
      exact (stock_party sid encS κ i x _).trans (by simp only [h,ite_true]; rfl)
    · refine ⟨(inputStep i x ot).1,family mem (inputStep i x ot).2 g,
        ⟨mem,_,hw,rfl⟩,fun n => ⟨rfl,?_⟩⟩
      exact (stock_party sid encS κ i x _).trans (by simp only [h,ite_false]; rfl)
  · cases h : triggerKeys q mem with
    | none =>
      right
      let r := quietStep q mem
      refine ⟨r.1,family r.2 ot g,⟨r.2,ot,quietStep_phase q mem hw,rfl⟩,fun n => ⟨?_,?_⟩⟩
      · simp [stop,family,triggerKeys_withSalt,h]
      · change (((stock sid encS κ).handle (.inl (.inr q))).run (family mem ot g n)) = _
        rw [stock_adv_quiet sid encS κ q _ hw (by simpa only [family,triggerKeys_withSalt] using h)]
        simp only [family,quietStep_withSalt,r]
        rfl
    | some k =>
      left
      intro n
      simp [stop,family,triggerKeys_withSalt,h]

theorem public_gate (sid : Sid) (encS : ProbComp P.EncCoins) (κ : ℕ) :
    PublicGate (core sid encS κ) (layout P Sid) Prod.snd :=
  stock_public sid encS κ

theorem core_run (sid : Sid) (encS : ProbComp P.EncCoins) (Z : Env P Sid) (κ : ℕ) (z : List Bool) :
    (core sid encS κ).run (Z κ z) (Z.init κ z) = ReceiverRuntime.execution sid encS Z κ z :=
  (publicView_run (stock sid encS κ) (Z κ z) (Z.init κ z)).symm

structure Draw (P : Params) (Sid : Type) where
  bank : Sid → FixedTables.Tables P
  mem : ReceiverCore.Memory P
  aux : P.BindTable

def sample (encS : ProbComp P.EncCoins) : ProbComp (Draw P Sid) := do
  let T ← independentTables P Sid
  let m ← (ReceiverCore.controller encS).init
  let U ← ProbComp.uniform P.BindTable
  return ⟨T,m,U⟩

def mem0 (d : Draw P Sid) : ReceiverRuntime.Memory P := ⟨{d.mem with phase := .wait1},none⟩
def start (d : Draw P Sid) := family (mem0 d) {} {tables := d.bank}

theorem init_law (sid : Sid) (encS : ProbComp P.EncCoins) (κ : ℕ) :
    (core sid encS κ).init.eval = (sample encS).eval.bind fun d =>
      (Cslib.Probability.PMF.uniformOfFintype P.Salt).map (start d) := by
  change (stock sid encS κ).init.eval = _
  rw [stock_init_eval_wait]
  simp only [sample, ProbComp.eval_bind, ProbComp.eval_uniform, ProbComp.eval_pure,
    PMF.bind_bind,PMF.pure_bind,start,mem0,PMF.bind_const]
  apply congrArg (PMF.bind _)
  funext T
  exact ReceiverSimPacket.init_resalt encS (fun m => PMF.pure
    (((⟨{m with phase := .wait1},none⟩ : ReceiverRuntime.Memory P), ({} : BatchState P)),
      ({tables := T} : State P Sid)))

def shadowGame (sid : Sid) (encS : ProbComp P.EncCoins) (Z : Env P Sid) (κ : ℕ) (z : List Bool) :
    PMF Bool :=
  let M := core sid encS κ
  let init := do
    let d ← sample encS
    let n ← ProbComp.uniform P.Salt
    return shadow M (layout P Sid) sid {tables := d.bank} d.aux (start d) n
  (machine M (layout P Sid) Prod.snd stop init).run (Z κ z) (Z.init κ z)

/-- At the actual receiver simulator the opening shadow costs at most
(2Q/\sqrt{|\mathsf{Salt}|}) for any output event of any public environment.
The right-hand experiment samples independent private simulator coins and
shared tables inside CSLib's ordinary global execution. -/
theorem qgExec_opening (sid : Sid) (encS : ProbComp P.EncCoins) (Z : Env P Sid) (κ : ℕ)
    (z : List Bool) (Q : ℕ)
    (hQ : OracleComp.IsCostBounded (portCost (cost (I := (Fin 2 × BatchInput P) ⊕ Schedule P))) (Z κ z) Q)
    (E : Set Bool) :
    |((shadowGame sid encS Z κ z).toOuterMeasure E).toReal -
      ((ReceiverRuntime.execution sid encS Z κ z).toOuterMeasure E).toReal| ≤
      2 * Q / √(Fintype.card P.Salt) := by
  rw [← core_run]
  exact distance (core sid encS κ) (layout P Sid) sid Prod.snd stop allowed
    (fun _ _ h n => by obtain ⟨_,_,_,rfl⟩ := h; rfl)
    (prefix_steps sid encS κ) (public_gate sid encS κ) (sample encS) start
    (fun d => {tables := d.bank}) Draw.aux (fun d => ⟨mem0 d,{},rfl,rfl⟩)
    (init_law sid encS κ) (Z κ z) hQ (Z.init κ z) E

omit [Nonempty P.Table] [Nonempty P.Offset] [Nonempty P.Seed] [Nonempty P.Salt] [Nonempty P.OutSalt] in

/-- Replacing the target binding slice leaves any main, first, or FS challenge
basis read unchanged, even while the caller has the entire pre-write shadow.
This uses the actual wide XOR, measurement and cleanup with an arbitrary
spectator/reference state. -/
theorem internal_read_shadow {m : ℕ} {Ref Other : Type} [Fintype Ref] [DecidableEq Ref]
    {OtherL : Other → Type} {OtherSpec : Other → Type}
    (sample : ProbComp (Sid → FixedTables.Tables P)) (g : State P Sid) (sid : Sid)
    (n : P.Salt) (U : P.BindTable) (h : HashPort) (hh : h ≠ .bind)
    (addr : SessionRouting.Word (h.inputBits P)) (ρ : DeviceState m Ref Unit)
    (other : (q : Other) → (OtherL q ↪ Fin (m + (addressBits P Sid + answerBits P))) →
      ProbOracleComp (WriteExecution.ClosedPorts (Fin (m + (addressBits P Sid + answerBits P)))) (OtherSpec q)) :
    let g' := ReceiverSaltBound.withBind g sid (Receiver.Bind.gateA (g.tables sid).bind U n)
    let Y := ReceiverBasisRead.nativeWord (Sid := Sid) h <$>
      ReceiverBasisRead.readPublic (Fin.natAddEmb m) (encode sid h addr)
    let d := zeroExtend ρ (addressBits P Sid + answerBits P)
    ProbOracleComp.runWith (closedHandler _)
      (ProbOracleComp.simulate (ReceiverBasisRead.resolvePublic (layout P Sid) sample g' other) Y) d =
    ProbOracleComp.runWith (closedHandler _)
      (ProbOracleComp.simulate (ReceiverBasisRead.resolvePublic (layout P Sid) sample g other) Y) d := by
  dsimp only
  rw [ReceiverBasisRead.run_readPublic_native, ReceiverBasisRead.run_readPublic_native]
  have hs : (ReceiverSaltBound.withBind g sid (Receiver.Bind.gateA (g.tables sid).bind U n)).tables sid =
      {g.tables sid with bind := Receiver.Bind.gateA (g.tables sid).bind U n} := by
    simp [ReceiverSaltBound.withBind]
  rw [hs]
  cases h <;> first | rfl | contradiction

end EchoOT.BatchOT.Global.ReceiverRuntimeHybrid
