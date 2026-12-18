import QromOT.Grouped.TailLoss
import QromOT.Grouped.PadHybrid

/-! # A common nonzero shift for all hidden pad addresses, including after programming -/
noncomputable section
namespace QromOT.BatchOT.Grouped.Shape.Encoding
open Cslib Cslib.Quantum Cslib.Crypto.Protocols.UC Cslib.Crypto.Protocols.UC.Quantum
open Cslib.Crypto.Protocols.UC.Quantum.ProgrammableRO (State)
open QromOT.BatchOTq
set_option synthInstance.maxSize 2400
set_option maxHeartbeats 900000
variable {P : Params} {S : Shape P}

namespace Transcript
open Finset Cslib.Probability.PMF
open scoped Classical BigOperators
local notation "𝒰" => Cslib.Probability.PMF.uniformOfFintype
open QromOT.BatchOTq.Receiver.Rows
open PadSwap (Shift swap realView fakeView)


def padSet (z : S.Seeds) (n : Shift P.L) : Set S.Address :=
  { a | ∃ i b, a = ⟨.pad,i,b,z (i,b) + n.val⟩ }

theorem pad_disjoint (z : S.Seeds) : Pairwise (Function.onFun Disjoint (padSet z)) := by
  intro n m h
  apply Set.disjoint_left.mpr
  rintro a ⟨i,b,rfl⟩ ⟨j,c,he⟩
  have h' := eq_of_heq (Sigma.mk.inj he).2
  obtain ⟨rfl,h'⟩ := Prod.mk.inj h'
  obtain ⟨rfl,h'⟩ := Prod.mk.inj h'
  exact h (Subtype.ext (add_left_cancel h'))

theorem set_off (T : S.Table) (x : S.Draw) (n : Shift P.L) (a : S.Address)
    (ha : a ∉ padSet x.1 n) :
    setPads T (swap n x).2.1 a = setPads T x.2.1 a := by
  rcases a with ⟨p,a⟩
  cases p <;> try rfl
  obtain ⟨i,b,v⟩ := a
  have hv : v ≠ x.1 (i,b) + n.val := by
    rintro rfl
    exact ha ⟨i,b,rfl⟩
  exact Function.update_of_ne hv _ _

theorem same_install (T U : S.Table) (L : S.Body) (h : BitVec P.wb) (a : S.Address)
    (ha : T a = U a) : install T L h a = install U L h a := by
  by_cases he : a = ⟨.bind,L⟩
  · subst a; simp [install]
  · simp only [install,Function.update_of_ne he,ha]

def stageTable (T : S.Table) (h : BitVec P.wb) (L : S.First → S.Body) :=
  switch T (installed T h L)

theorem scene_off (T : S.Table) (x : S.Draw) (n : Shift P.L)
    (h : BitVec P.wb) (L : S.First → S.Body) (y : Log S)
    (a : S.Address) (ha : a ∉ padSet x.1 n) :
    stageTable (setPads T (swap n x).2.1) h L y a =
      stageTable (setPads T x.2.1) h L y a := by
  have e := set_off T x n a ha
  rcases y with ⟨_|_|_,_⟩ <;> first | exact e | exact same_install _ _ _ _ _ e

variable {Sid W Ref : Type} [DecidableEq Sid] [Wires W] [Fintype Ref] [DecidableEq Ref]
    (sid : Sid) (E : S.Encoding Sid) (Y : E.CallerProgram W Bool) (ρ : Device W Ref)
    (g : GlobalState S Sid)

variable (H : RowHiding P) (T : S.Table) (s : S.Sender) (h : BitVec P.wb)
    (v : Tails H S) (split : Bool) [Disclosure S.codec]

def packetView (k : S.First) (V : S.View) :=
  packet H T s k (keep H T true k) v (exposed s.base (difference T s h split k) V)

def pads (priv : Bool) (x : S.Draw) (k : S.First) :=
  packetView H T s h v split k (viewFor H id T priv x k)

def padScore (priv : Bool) (x : S.Draw) (J : S.PadTable) :=
  let L := pads H T s h v split priv x
  score sid E Y ρ g (stageTable (setPads T J) h L) (normal T s h L)

theorem pad_query [Nonempty (Shift P.L)] {Q : ℕ} (hq : OracleComp.IsCostBounded (E.count W) Y Q)
    (x : S.Draw) :
    |(𝔼 n : Shift P.L, padScore sid E Y ρ g H T s h v split true x (swap n x).2.1) -
      padScore sid E Y ρ g H T s h v split true x x.2.1| ≤ Q * 2 / √(Fintype.card (Shift P.L)) := by
  let L := pads H T s h v split true x
  exact all_loss sid E Y ρ g hq
    (fun n => stageTable (setPads T (swap n x).2.1) h L) (fun _ => padSet x.1)
    (normal T s h L) (stageTable (setPads T x.2.1) h L)
    (fun _ => pad_disjoint x.1) (fun y n => scene_off T x n h L y)

end Transcript
end QromOT.BatchOT.Grouped.Shape.Encoding
