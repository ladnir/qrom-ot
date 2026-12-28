import QromOT.Efficiency.Oracle.Foreign.Local

/-! # Adaptive sessions in a single polynomial bank -/
noncomputable section
namespace QromOT.BatchOT.Global.ForeignSeed
open Cslib Cslib.Quantum Cslib.Crypto.Protocols.UC Cslib.Crypto.Protocols.UC.Quantum
open QromOT.BatchOTq AuthenticatedLayout GlobalLayout SessionRouting FourPort NativeSequence
open Cslib.Quantum.PurifiedOracle Cslib.Quantum.CompressedOracle OracleHistory ReceiverWide
open OracleComp (IsCostBounded)
set_option backward.isDefEq.respectTransparency false

variable {P : Params} {Sid W O α β : Type} [Session Sid] [DecidableEq Sid]

abbrev TargetMachine (P : Params) (O : Type) :=
  QMachine O (fun _ : Empty => Empty) OracleSpec.empty (FS.SenderSim.RL P)
    (FS.ReceiverExchange.RSpec4 P)

abbrev Local {V : Type} (n : ℕ) (p : Bank P Sid → ProbOracleComp (ClosedPorts V) β) :=
  GatesTableLocal (Val P Sid) (fun b => ∃ y, ∀ t, b t = y) n p

omit [DecidableEq Sid] in
theorem const_local {V : Type} (Y : ProbOracleComp (ClosedPorts V) β) :
    Local (P := P) (Sid := Sid) 0 (fun _ => Y) := by
  induction Y using PFunctor.FreeM.rec with
  | pure y => exact .ret _ ⟨y, fun _ => rfl⟩
  | liftBind q cont ih =>
    rcases q with k | (⟨k,w,U | _⟩ | ⟨⟨⟩,_⟩)
    · exact .sample k (fun _ => cont) ih
    · exact .same w U (fun _ => cont) (ih ())
    · exact .measure w (fun _ => cont) ih

omit [DecidableEq Sid] in
theorem prefix_local (M : TargetMachine P O) (x : M.State)
    (Y : ProbOracleComp (Target P W) α) {n : ℕ}
    (f : Bank P Sid → α → ProbOracleComp (Target P W) β)
    (h : ∀ a r, Local n (fun t => (M.host W).runFrom (f t a) r)) :
    Local n (fun t => (M.host W).runFrom (Y >>= f t) x) := by
  simp only [Machine.runFrom_bind]
  rw [← Nat.zero_add n]
  refine (const_local ((M.host W).runFrom Y x)).bind
    (g := fun t v => (M.host W).runFrom (f t v.1) v.2) ?_
  rintro b ⟨y,hy⟩
  simp only [hy]
  exact h _ _

theorem wide_local (M : TargetMachine P O) (s : Sid) (x : M.State)
    (e : Fin (addressBits P Sid + answerBits P) ↪ W) {n : ℕ}
    (f : Bank P Sid → Unit → ProbOracleComp (Target P (Register P W)) β)
    (h : ∀ a r, Local n (fun t => (M.host _).runFrom (f t a) r)) :
    Local (n + 1) (fun t => (M.host _).runFrom
      (wideQuery (layout P Sid) s (raw t) e >>= f t) x) := by
  simp only [wide_split,bind_assoc]
  apply prefix_local
  intro a r
  let wires := (PhysicalRouting.publicEmbedding (P := P) (a := addressBits P Sid) (b := answerBits P)).trans
    (placement e)
  let U := fun t : Bank P Sid => xorGate (PhysicalRouting.foreignAnswer (layout P Sid) s (raw t))
  have eqn (t : Bank P Sid) :
      placeQuery e (.inl (PhysicalRouting.routing (layout P Sid) s (raw t)).foreign.op) =
        ProbOracleComp.query (spec := Target P (Register P W)) (.inl ⟨_,wires,.unitary (U t)⟩) := rfl
  simp only [eqn]
  exact .query (wires.trans Function.Embedding.inl) U _ (foreign_local s) _ (h () r)

theorem compile_local (M : TargetMachine P O) (s : Sid) (x : M.State)
    {Z : ProbOracleComp (Source P W (addressBits P Sid) (answerBits P)) β} {n : ℕ}
    (hZ : IsCostBounded (portCost (ReceiverFSContext.publicCost (P := P))) Z n) :
    Local n (fun t => (M.host _).runFrom (compile (layout P Sid) s (raw t) Z) x) := by
  induction hZ generalizing x with
  | pure a n => exact .ret _ ⟨(a,x), fun _ => rfl⟩
  | liftBind q cont n _ ih =>
    rcases q with j | (op | ⟨(p | q) | ⟨⟩,e⟩)
    · exact .sample j _ fun i => ih i x
    · exact prefix_local M x (ProbOracleComp.query (spec := Target P (Register P W))
        (.inl (op.map Function.Embedding.inl)))
        (fun t i => compile (layout P Sid) s (raw t) (cont i)) ih
    · exact prefix_local M x (ProbOracleComp.query (spec := Target P (Register P W))
        (.inr ⟨.inl p,e.trans Function.Embedding.inl⟩))
        (fun t i => compile (layout P Sid) s (raw t) (cont i)) ih
    · exact prefix_local M x (ReceiverWide.classical q)
        (fun t i => compile (layout P Sid) s (raw t) (cont i)) ih
    · exact wide_local M s x e (fun t i => compile (layout P Sid) s (raw t) (cont i)) ih

open FS.Seeded

variable [Wires W] [Wires O] [Nonempty P.Table] [Nonempty P.Seed]

/-- Replace the auxiliary table behind the public caller on the entire run.
Arbitrary independent target handlers can process the other four imports. -/
theorem replace_run {Ref : Type} [Fintype Ref] [DecidableEq Ref] [Fintype β]
    (M : TargetMachine P O) (s : Sid)
    {Z : ProbOracleComp (ReceiverPublicCaller.Input P Sid W) β} {n : ℕ}
    (hZ : IsCostBounded (portCost ReceiverPublicCaller.price) Z n)
    {D : Type} [Fintype D] [Nonempty D] {H : D → Bank P Sid}
    (hH : FoolsLocal (Val := Val P Sid) (2*n) H)
    (ρ : DeviceState (Wires.card (Register P W)) Ref Unit) :
    (ProbComp.uniform D).eval.bind (fun c =>
      M.run (ReceiverPublicCaller.caller s (unpack (H c)) Z) ρ) =
    M.run (OTSampleCaller.caller s Z) ρ := by
  rw [OTSampleCaller.run]
  let f (t : Bank P Sid) := M.run (ReceiverPublicCaller.caller s (unpack t) Z) ρ
  have hbank : (ProbComp.uniform (Bank P Sid)).eval.bind f =
      (Programmable.independentTables P Sid).eval.bind fun b =>
        M.run (ReceiverPublicCaller.caller s b Z) ρ := by
    rw [ProbComp.eval_uniform, ← uniform_bank,PMF.bind_map]
    simp only [f, Function.comp_def, unpack_read]
  rw [← hbank]
  unfold f
  simp only [QMachine.run_eq_bind]
  rw [PMF.bind_comm]
  conv_rhs => rw [PMF.bind_comm]
  apply congrArg (PMF.bind M.init.eval)
  funext x
  have h := compile_local M s x (ReceiverPublicCaller.relabel_cost Z hZ)
  have hm := (h.map Prod.fst (P' := fun b => ∃ a, ∀ t, b t = a)
    (by rintro b ⟨y,hy⟩; exact ⟨y.1,fun t => congrArg Prod.fst (hy t)⟩)).toTableLocal Ref (fun _ hb => hb)
  let : ∀ x, DecidableEq (Val P Sid x) := fun _ => Classical.typeDecidableEq _
  exact seeded_run_dep hm hH (zeroExtend ρ (Wires.card O))

/-- A single draw before all public actions, including actions before setup. -/
def caller (s : Sid) (H : Hashes P Sid) (n : ℕ)
    (Z : ProbOracleComp (ReceiverPublicCaller.Input P Sid W) β) :
    ProbOracleComp (Target P (Register P W)) β := do
  let c ← ProbOracleComp.sample (ProbComp.uniform (Seed H (2*n)))
  ReceiverPublicCaller.caller s (unpack (table H c)) Z

theorem caller_run {Ref : Type} [Fintype Ref] [DecidableEq Ref] [Fintype β]
    (M : TargetMachine P O) (s : Sid) (H : Hashes P Sid) (hout : ∀ d, Nonempty (P.Out d))
    {Z : ProbOracleComp (ReceiverPublicCaller.Input P Sid W) β} {n : ℕ}
    (hZ : IsCostBounded (portCost ReceiverPublicCaller.price) Z n)
    (ρ : DeviceState (Wires.card (Register P W)) Ref Unit) :
    M.run (caller s H n Z) ρ = M.run (OTSampleCaller.caller s Z) ρ := by
  refine Eq.trans ?_ (replace_run M s hZ (fools H hout (2*n)) ρ)
  simp only [QMachine.run_eq_closedCall,caller,ProbOracleComp.runWith_sample_bind,PMF.map_bind]
  exact PMF.bind_comm ..

end QromOT.BatchOT.Global.ForeignSeed
