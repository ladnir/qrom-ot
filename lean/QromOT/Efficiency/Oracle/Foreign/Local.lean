import QromOT.Efficiency.Oracle.Foreign.Family
import QromOT.Global.Security.SampleCaller

/-! # Foreign-table locality of the actual four-port translation -/
noncomputable section
namespace QromOT.BatchOT.Global.ForeignSeed
open Cslib Cslib.Quantum Cslib.Crypto.Protocols.UC Cslib.Crypto.Protocols.UC.Quantum
open QromOT.BatchOTq AuthenticatedLayout GlobalLayout SessionRouting FourPort NativeSequence
open Cslib.Quantum.PurifiedOracle Cslib.Quantum.CompressedOracle OracleHistory ReceiverWide
open OracleComp (IsCostBounded)
set_option backward.isDefEq.respectTransparency false

variable {P : Params} {Sid W O α β : Type} [Session Sid] [DecidableEq Sid]

abbrev raw (t : Bank P Sid) :=
  Programmable.answer (layout P Sid) { tables := unpack t }

def index (s : Sid) (x : Word (addressBits P Sid)) : Option (Sid × Key P) :=
  if ((layout P Sid).decode x).any (fun p => decide (p.1 ≠ s)) then decodeAddress x else none

theorem foreign_eq (s : Sid) (t : Bank P Sid) :
    PhysicalRouting.foreignAnswer (layout P Sid) s (raw t) =
      typedTableAnswer (V := Val P Sid) (fun p => encodeAnswer (Sid := Sid) p.2) (index s) t := by
  funext x
  unfold PhysicalRouting.foreignAnswer raw index
  rw [← answer_native]
  simp only [read_unpack,Quantum.ProgrammableRO.State.answer,typedTableAnswer]
  split
  · rfl
  · rfl

theorem foreign_local (s : Sid) :
    IsLocalKraus (V := Val P Sid) (fun (_ : Unit) t =>
      (xorGate (PhysicalRouting.foreignAnswer (layout P Sid) s (raw t)) :
        Matrix (Word (addressBits P Sid + answerBits P)) _ ℂ))
      (addrProj (b := answerBits P) (index s)) := by
  simp only [foreign_eq]
  apply isLocalKraus_xorGate_decode (V := Val P Sid) (index s) (fun p v => encodeAnswer (P := P) (Sid := Sid) p.2 v)
    (fun _ _ => false)
  intro t x
  unfold typedTableAnswer
  cases index s x <;> rfl

variable {a b : ℕ}

def front (L : Layout P Sid a b) (s : Sid) (e : Fin (a+b) ↪ W) :
    List HashPort → ProbOracleComp (Target P (Register P W)) Unit
  | [] => pure ()
  | h :: hs => do
    let R := PhysicalRouting.routing L s (fun _ => 0)
    let _ ← placeQuery e (.inl (R.enter h).op)
    let _ ← placeQuery e (.inr ⟨h.command P, R.lend h⟩)
    let _ ← placeQuery e (.inl (R.leave h).op)
    front L s e hs

omit [Session Sid] in
theorem wide_split (L : Layout P Sid a b) (s : Sid) (f : Word a → Word b)
    (e : Fin (a+b) ↪ W) :
    wideQuery L s f e = (front L s e order >>= fun _ =>
      placeQuery e (.inl (PhysicalRouting.routing L s f).foreign.op)) := by
  unfold wideQuery
  generalize order = hs
  induction hs with
  | nil =>
    simp only [NativeSequence.run,device,ProbOracleComp.simulate_bind,ProbOracleComp.simulate_query,
      ProbOracleComp.simulate_pure, front,pure_bind, map_eq_bind_pure_comp,bind_assoc]
    rfl
  | cons h hs ih =>
    simp only [NativeSequence.run,device,ProbOracleComp.simulate_bind,ProbOracleComp.simulate_query,
      ProbOracleComp.simulate_pure,front, map_eq_bind_pure_comp,bind_assoc,pure_bind] at *
    apply bind_congr; intro _
    apply bind_congr; intro _
    apply bind_congr; intro _
    exact ih

end QromOT.BatchOT.Global.ForeignSeed
