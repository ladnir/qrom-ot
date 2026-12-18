import QromOT.Grouped.PadScene

/-! # Reindexing pads after the adaptive first message -/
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

variable {Sid W Ref : Type} [DecidableEq Sid] [Wires W] [Fintype Ref] [DecidableEq Ref]
    (sid : Sid) (E : S.Encoding Sid) (Y : E.CallerProgram W Bool) (ρ : Device W Ref)
    (g : GlobalState S Sid)

variable (H : RowHiding P) (T : S.Table) (s : S.Sender) (h : BitVec P.wb)
    (v : Tails H S) (split : Bool) [Disclosure S.codec] [Nonempty S.First]

def pick (j : Option S.First) := j.getD Classical.ofNonempty

def test (j : Option S.First) (B : S.Table) (L : S.Response) (F : Late P) :=
  part sid E Y ρ g keyOf j (stageTable B h (fun _ => L.1)) ⟨fun _ => L,fun _ => F⟩

omit [Disclosure S.codec] in
theorem test_sum (B : S.Table) (L : S.First → S.Body) (f : Strategy S)
    (he : ∀ k, (f.first k).1 = L k) :
    score sid E Y ρ g (stageTable B h L) f =
      ∑ j, test sid E Y ρ g h j B (f.first (pick j)) (f.last (pick j)) := by
  rw [score_sum sid E Y ρ g keyOf]
  refine sum_congr rfl fun j _ => ?_
  apply switch_eq
  rintro k rfl
  exact ⟨congrArg (fun x => install B x h) (he k).symm,rfl,rfl⟩

def padPart (j : Option S.First) (J : S.PadTable) (V : S.View) :=
  let k := pick j
  let L := packetView H T s h v split k V
  let f := normal T s h (fun _ => L)
  test sid E Y ρ g h j (setPads T J) (f.first k) (f.last k)

theorem pad_parts (priv : Bool) (x : S.Draw) (J : S.PadTable) :
    padScore sid E Y ρ g H T s h v split priv x J =
      ∑ j, padPart sid E Y ρ g H T s h v split j J (viewFor H pick T priv x j) :=
  test_sum sid E Y ρ g h (setPads T J) (pads H T s h v split priv x)
    (normal T s h (pads H T s h v split priv x)) (fun _ => rfl)

theorem pad_relabel (n : Shift P.L) :
    (𝔼 x : S.Draw, padScore sid E Y ρ g H T s h v split true x (swap n x).2.1) =
      𝔼 x : S.Draw, padScore sid E Y ρ g H T s h v split false x x.2.1 := by
  simp only [pad_parts]
  exact PadSwap.relabel (fun j => Function.uncurry (only (S.retain H T (pick j)))) n
    (padPart sid E Y ρ g H T s h v split)

def padMean (priv : Bool) :=
  𝔼 x : S.Draw, padScore sid E Y ρ g H T s h v split priv x x.2.1

theorem pad_step_loss [Nonempty (Shift P.L)] {Q : ℕ}
    (hq : OracleComp.IsCostBounded (E.count W) Y Q) :
    |padMean sid E Y ρ g H T s h v split false -
      padMean sid E Y ρ g H T s h v split true| ≤ Q * 2 / √(Fintype.card (Shift P.L)) := by
  have he : padMean sid E Y ρ g H T s h v split false =
      𝔼 x : S.Draw, 𝔼 n : Shift P.L, padScore sid E Y ρ g H T s h v split true x (swap n x).2.1 := by
    rw [expect_comm]
    simp only [pad_relabel,expect_const univ_nonempty,padMean]
  rw [he]
  exact avg_le (pad_query sid E Y ρ g H T s h v split hq)

theorem pad_middle (both : Passive.BothTails P H) :
    (𝔼 r, padMean sid E Y ρ g H T {s with base := r} h v false true) =
      (𝔼 r, padMean sid E Y ρ g H T {s with base := r} h v true true) := by
  simp only [padMean,pad_parts,expect_sum_comm]
  exact sum_congr rfl fun j _ => middle (S.retain H T (pick j)) H both T s (pick j) v
    (preview T (pick j) h) (fun J => test sid E Y ρ g h j (setPads T J))

end Transcript
end QromOT.BatchOT.Grouped.Shape.Encoding
