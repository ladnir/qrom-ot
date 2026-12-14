import QromOT.Efficiency.Honest.Field
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.FoldBounds

/-! Finite binary inner products on encoded labels with bounded workspace. -/

noncomputable section
namespace QromOT.BatchOT.Global.HonestQPTField

open Cslib Cslib.Crypto.Protocols.UC Cslib.Crypto.Protocols.UC.Quantum
open Turing.MultiTapeTM ComputableInPolyTime
open QromOT.BatchOT QromOT.BatchOTq CertifiedNetworkPorts

variable {F : ℕ → Params} {D : ∀ k, CertifiedNetworkCodecs.Fields (F k)}

abbrev Term := Word × Word
abbrev encTerm := encProd encBits encBits

def mixStep (A : Algebra F D) (k : ℕ) (s : Word) (t : Term) : Word :=
  (addMasked A k s t.1 t.2).take (F k).labCode.width

def mixWord (A : Algebra F D) (k : ℕ) (ts : List Term) : Word :=
  ts.foldl (mixStep A k) (A.zero k)

theorem mixStep_exact (A : Algebra F D) (k : ℕ) (z x : (F k).L) (b : ZMod 2) :
    mixStep A k (word (F k).labCode z) (word zmod2Code b,word (F k).labCode x) =
      word (F k).labCode (z + b • x) := by
  simp only [mixStep, addMasked_word]
  apply List.take_of_length_le
  exact le_of_eq List.length_ofFn

private theorem mix_fold (A : Algebra F D) (k : ℕ) {ι : Type}
    (a : ι → ZMod 2) (c : ι → (F k).L) (xs : List ι) (z : (F k).L) :
    (xs.map (fun j => (word zmod2Code (a j),word (F k).labCode (c j)))).foldl
      (mixStep A k) (word (F k).labCode z) =
        word (F k).labCode (z + (xs.map (fun j => a j • c j)).sum) := by
  induction xs generalizing z with
  | nil => simp
  | cons x xs ih =>
    simp only [List.map_cons, List.foldl_cons, mixStep_exact, ih, List.sum_cons, add_assoc]

/-- The encoded reduction has the actual protocol's finite sum. The caller can
supply any enumeration of the row indices and need not sort it. -/
theorem mixWord_exact (A : Algebra F D) (k : ℕ) {ι : Type} [Fintype ι]
    (a : ι → ZMod 2) (c : ι → (F k).L) :
    mixWord A k (Finset.univ.toList.map (fun j => (word zmod2Code (a j),word (F k).labCode (c j)))) =
      word (F k).labCode (mix a c) := by
  rw [mixWord, A.zero_exact, mix_fold, zero_add]
  congr 1
  simp [mix]

theorem mixWord_lift (A : Algebra F D)
    (width : ComputableInPolyTime (fun k => (F k).labCode.width) encUnary encUnary)
    {α : Type} {input : α ↪ Word} {k : α → ℕ} {ts : α → List Term}
    (hk : ComputableInPolyTime k input encUnary)
    (hts : ComputableInPolyTime ts input (encList encTerm)) :
    ComputableInPolyTime (fun a => mixWord A (k a) (ts a)) input encBits := by
  let stepInput := encProd (encProd encUnary encBits) encTerm
  let stepType := (ℕ × Word) × Term
  have hp : ComputableInPolyTime (fun p : stepType => p.1.1) stepInput encUnary :=
    (ComputableInPolyTime.fst _ _).comp (ComputableInPolyTime.fst _ _)
  have hs : ComputableInPolyTime (fun p : stepType => p.1.2) stepInput encBits :=
    (ComputableInPolyTime.snd _ _).comp (ComputableInPolyTime.fst _ _)
  have ha : ComputableInPolyTime (fun p : stepType => p.2.1) stepInput encBits :=
    (ComputableInPolyTime.fst _ _).comp (ComputableInPolyTime.snd _ _)
  have hz : ComputableInPolyTime (fun p : stepType => p.2.2) stepInput encBits :=
    (ComputableInPolyTime.snd _ _).comp (ComputableInPolyTime.snd _ _)
  have hh := ComputableInPolyTime.bitsTakeWithInput (addMasked_lift A hp hs ha hz) (width.comp hp)
  exact ComputableInPolyTime.foldlWith_inv hk hts (A.zero_ppt.comp hk) hh
    (fun a acc => acc.length ≤ (F (k a)).labCode.width)
    (fun a => by rw [A.zero_exact]; exact le_of_eq List.length_ofFn)
    (fun _ _ _ _ _ => by apply List.length_take_le)
    (width.comp hk).polyBounded
    (fun a acc h => by simpa using h)

end QromOT.BatchOT.Global.HonestQPTField
