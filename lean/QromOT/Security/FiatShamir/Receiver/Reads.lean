import QromOT.Security.FiatShamir.Sender.Bounded

/-! # Four-round receiver adapter with on-demand Fiat–Shamir reads -/
noncomputable section
namespace QromOT.BatchOT.FS.ExtraReads
open QromOT.BatchOTq Cslib Cslib.Quantum Cslib.Quantum.CompressedOracle
open Cslib.Crypto.Protocols.UC Cslib.Crypto.Protocols.UC.Quantum RoutedOracle
open ReceiverExchange (InnerL InnerSpec OuterRep)
open KeyMemory (ExtraL ExtraR)
variable {P : Params}

abbrev Ports (P : Params) (W : Type) := QPorts W (Sum.elim (InnerL P) (ExtraL P)) (InnerSpec P ⊕ₒ ExtraR P)
abbrev Controller (P : Params) := QMachine Empty (Sum.elim (InnerL P) (ExtraL P)) (InnerSpec P ⊕ₒ ExtraR P)
  (CutLend P) (netSpec (RoutedNetQ 2 (BatchInput P) (Query P)) (OuterRep P))
abbrev tab [Nonempty P.Seed] := Compact.Parallel.keepRight (Oracles.twoTables P) (InnerL P) (InnerSpec P)
abbrev backend [Nonempty P.Seed] := Compact.Parallel.keepRight (Oracles.twoCompressed P) (InnerL P) (InnerSpec P)

def wireCall {V : Type} (q : NetQ P) (e : LN P q ↪ V) : ProbOracleComp (Ports P V) (NetR P) := do
  let a ← ProbOracleComp.query (spec := Ports P V) (.inr ⟨.inl (.inr q),e⟩)
  return match a with | .inr f => f | .inl _ => none

def inject {V : Type} (f : Flight P) : ProbOracleComp (Ports P V) (NetR P) :=
  wireCall (.inject 1 f) (Function.Embedding.ofIsEmpty (α := Empty))

def firstRead {V : Type} (K : P.Flight1) : ProbOracleComp (Ports P V) (BitVec P.wb) :=
  ProbOracleComp.query (spec := Ports P V) (.inr ⟨.inr (.inl (.read K)),(Function.Embedding.ofIsEmpty : Empty ↪ V)⟩)

def challengeRead {V : Type} (a : Digests P) : ProbOracleComp (Ports P V) P.Seed :=
  ProbOracleComp.query (spec := Ports P V) (.inr ⟨.inr (.inr (.read a)),(Function.Embedding.ofIsEmpty : Empty ↪ V)⟩)

def firstGate {V : Type} (e : Fin (bits P.Flight1 + P.wb) ↪ V) : ProbOracleComp (Ports P V) Unit :=
  ProbOracleComp.query (spec := Ports P V) (.inr ⟨.inr (.inl (.query (fun _ => false))),e⟩)

def challengeGate {V : Type} (mask : Digests P → Bool) (e : Fin (bits (Digests P) + bits P.Seed) ↪ V) :
    ProbOracleComp (Ports P V) Unit :=
  ProbOracleComp.query (spec := Ports P V) (.inr ⟨.inr (.inr (.query mask)),e⟩)

abbrev Reg := Empty ⊕ Empty ⊕ Empty

theorem switch [Nonempty P.Seed] {OF ι : Type} [Wires OF] {LP EP : ι → Type}
    (D : Controller P) (K : Compact.Parallel.Closed OF (Sum.elim LP (InnerL P)) (EP ⊕ₒ InnerSpec P)) :
    Compact.RunEq (((D.comp backend).liftRight LP EP).comp K) (((D.comp tab).liftRight LP EP).comp K) := by
  intro W Ref α _ _ _ Z ψ
  rw [QMachine.liftRight_comp,QMachine.liftRight_comp]
  exact (QMachine.run_comp_assoc _ _ _ Z ψ).trans
    ((Compact.RunEq.comp (Compact.Interchange.lifted_congr LP EP (Oracles.twoCompressed P) K (Oracles.two_run P))
      (D.liftRight LP EP) Z ψ).trans (QMachine.run_comp_assoc _ _ _ Z ψ).symm)

namespace Receiver
def process {V : Type} (m : Message P) : ProbOracleComp (Ports P V) (Option (Message P)) := do
  let f ← inject (ReceiverExchange.encode m)
  match m,f with
  | .keys K,some (.f2 h) =>
    let d ← firstRead K
    let ρ ← challengeRead (d,h)
    let f' ← inject (.f3 ρ)
    return f'.bind ReceiverExchange.decode
  | _,_ => return f.bind ReceiverExchange.decode

abbrev Mail (P : Params) := Option (Message P)

def reply {V : Type} (s : Mail P) (m : Message P) : ProbOracleComp (Ports P V) (OuterRep P × Mail P) :=
  (fun r => (.inr r,s)) <$> process m

def net : (q : Query P) → Mail P → ProbOracleComp (Ports P (Empty ⊕ lend P q)) (OuterRep P × Mail P)
  | .deliver i,s => if i = 0 then s.elim (pure (.inr none,s)) (reply s) else pure (.inr none,s)
  | .inject i m,s => if i = 1 then reply (some m) m else pure (.inr none,s)
  | .read i,s => if i = 0 then do
      let f ← wireCall (.read 0) (Function.Embedding.ofIsEmpty (α := Empty))
      return (.inr (f.bind ReceiverExchange.decode),s)
    else pure (.inr s,s)
  | .main,s => do
    let _ ← wireCall (.ro .mainQuery) Function.Embedding.inr
    return (.inr none,s)
  | .bind,s => do
    let _ ← wireCall (.ro .bindQuery) Function.Embedding.inr
    return (.inr none,s)
  | .first,s => do
    let _ ← firstGate Function.Embedding.inr
    return (.inr none,s)
  | .challenge,s => do
    let _ ← challengeGate (fun _ => false) Function.Embedding.inr
    return (.inr none,s)

def controller (P : Params) : Controller P where
  State := Mail P
  init := pure none
  handle
    | .inl _ => fun s => pure (.inl none,s)
    | .inr q => net q

open OracleComp (IsQueryBounded IsCostBounded)
private theorem wireBound {V : Type} (q : NetQ P) (e : LN P q ↪ V) : IsQueryBounded (wireCall q e) 1 :=
  (IsCostBounded.query _).bind (m := 0) fun _ => .pure _ _

theorem processBound {V : Type} (m : Message P) : IsQueryBounded (process (V := V) m) 4 := by
  apply (wireBound _ _).bind (m := 3)
  intro out
  split
  · exact (IsCostBounded.query _).bind (m := 2) fun _ => (IsCostBounded.query _).bind (m := 1) fun _ =>
      (wireBound _ _).bind (m := 0) fun _ => .pure _ _
  · exact .pure _ _

theorem controllerBound : (controller P).IsBounded 4 := by
  refine ⟨.pure _ _,?_⟩
  rintro (i|q) s
  · exact .pure _ _
  have rep (m : Message P) (v : Mail P) {V : Type} : IsQueryBounded (reply (V := V) v m) 4 :=
    (OracleComp.isCostBounded_map_iff _ _ _).mpr (processBound m)
  cases q with
  | deliver i =>
    rcases fin_two_cases i with rfl|rfl <;> cases s <;> first | exact .pure _ _ | exact rep _ _
  | inject i m => rcases fin_two_cases i with rfl|rfl <;> first | exact .pure _ _ | exact rep _ _
  | read i =>
    rcases fin_two_cases i with rfl|rfl
    · exact ((wireBound _ _).bind (m := 0) fun _ => IsCostBounded.pure _ _).mono (by decide)
    · exact .pure _ _
  | main | bind => exact ((wireBound _ _).bind (m := 0) fun _ => IsCostBounded.pure _ _).mono (by decide)
  | first | challenge => exact ((IsCostBounded.query _).bind (m := 0) fun _ => IsCostBounded.pure _ _).mono (by decide)

end Receiver
end QromOT.BatchOT.FS.ExtraReads
