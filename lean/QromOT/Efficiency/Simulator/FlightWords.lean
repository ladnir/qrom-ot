import QromOT.Efficiency.Honest.Field
import QromOT.Efficiency.Simulator.ReadEntry
import QromOT.Efficiency.Simulator.State

/-! # Encoded choice, tag-pair and payload-pair arithmetic in the receiver simulator -/

noncomputable section
set_option backward.isDefEq.respectTransparency false
namespace QromOT.BatchOT.Global.SimQPT

open Cslib Cslib.Probability Cslib.Crypto.Protocols.UC.Quantum
open QromOT.BatchOTq Compact Receiver.Sim Receiver.HiddenSpike CertifiedNetworkCodecs CertifiedNetworkPorts
open HonestQPTField CertifiedPartyUniform
open Turing.MultiTapeTM ComputableInPolyTime

def pairWithKnown (b known other : List Bool) : List Bool :=
  if branch b then other ++ known else known ++ other

theorem pairWithKnown_exact {X : Type} (c : BitCode X) (b : ZMod 2) (x y : X) :
    pairWithKnown (word zmod2Code b) (word c x) (word c y) =
      word (both c) (fun a => if a = b then x else y) := by
  have h (f : ZMod 2 → X) : word (both c) f = word c (f 0) ++ word c (f 1) := by
    apply List.ext_getElem
    · simp only [List.length_append, length_word, both, BitCode.transfer_width, BitCode.pi_width, Nat.two_mul]
    intro j h₁ h₂
    have hj : j < 2 * c.width := by simpa only [length_word,both,BitCode.transfer_width,BitCode.pi_width] using h₁
    have hw : 0 < c.width := by omega
    have hdivbound : j / c.width < 2 := (Nat.div_lt_iff_lt_mul hw).2 (by simpa [Nat.mul_comm] using hj)
    change (List.ofFn ((both c).enc f))[j] = _
    erw [List.getElem_ofFn]
    change (c.enc (f ((ZMod.finEquiv 2) ⟨j / c.width,hdivbound⟩))) ⟨j % c.width,Nat.mod_lt _ hw⟩ =
      (word c (f 0) ++ word c (f 1))[j]
    by_cases hlt : j < c.width
    · rw [List.getElem_append_left (by simpa only [length_word])]
      change _ = (List.ofFn (c.enc (f 0)))[j]'(by simpa only [List.length_ofFn] using hlt)
      erw [List.getElem_ofFn]
      change _ = (c.enc (f 0)) ⟨j,hlt⟩
      have hidx : (⟨j / c.width,hdivbound⟩ : Fin 2) = 0 := Fin.ext (Nat.div_eq_of_lt hlt)
      rw [hidx]
      exact congrArg (c.enc (f 0)) (Fin.ext (Nat.mod_eq_of_lt hlt))
    · have hge : c.width ≤ j := Nat.le_of_not_gt hlt
      rw [List.getElem_append_right (by simpa only [length_word])]
      have hj' : j - c.width < c.width := by omega
      simp only [length_word]
      change _ = (List.ofFn (c.enc (f 1)))[j - c.width]'(by simpa only [List.length_ofFn] using hj')
      erw [List.getElem_ofFn]
      change _ = (c.enc (f 1)) ⟨j - c.width,hj'⟩
      have hdiv : j / c.width = 1 := (Nat.div_eq_iff hw).2 (by omega)
      have hsum := Nat.mod_add_div j c.width
      rw [hdiv, Nat.mul_one] at hsum
      have hmod : j % c.width = j - c.width := by omega
      have hidx : (⟨j / c.width,hdivbound⟩ : Fin 2) = 1 := Fin.ext hdiv
      rw [hidx]
      exact congrArg (c.enc (f 1)) (Fin.ext hmod)
  rw [h, pairWithKnown, branch_word]
  have hb : b = 0 ∨ b = 1 := by revert b; decide
  rcases hb with rfl | rfl <;> simp

theorem pairWithKnown_ppt {α : Type} {i : α ↪ List Bool} {b x y : α → List Bool}
    (hb : ComputableInPolyTime b i encBits) (hx : ComputableInPolyTime x i encBits)
    (hy : ComputableInPolyTime y i encBits) :
    ComputableInPolyTime (fun a => pairWithKnown (b a) (x a) (y a)) i encBits :=
  (branch_lift hb).ite (bitsAppend hy hx) (bitsAppend hx hy)

variable {F : ℕ → Params} {D : ∀ k, Fields (F k)} (A : Algebra F D)

def chosenWord (k : ℕ) (label correction : List Bool) : List Bool :=
  xor (A.parity.run (k,label)) correction

theorem chosenWord_exact (k : ℕ) (r : (F k).Row → (F k).L) (f5 : (F k).Flight5) (j : Fin (F k).n) :
    chosenWord A k (word (F k).labCode (yj r f5 j)) (word zmod2Code (f5.2 j)) =
      word zmod2Code (chosen r f5 j) := by
  rw [chosenWord, A.parity.exact, xor_word, chosen]

theorem chosenWord_ppt {α : Type} {i : α ↪ List Bool} {k : α → ℕ} {lab correction : α → List Bool}
    (hk : ComputableInPolyTime k i encUnary) (hl : ComputableInPolyTime lab i encBits)
    (hc : ComputableInPolyTime correction i encBits) :
    ComputableInPolyTime (fun a => chosenWord A (k a) (lab a) (correction a)) i encBits :=
  xor_lift (A.parity.lift hk hl) hc

theorem tagsWord_exact (k : ℕ) (r : (F k).Row → (F k).L) (η : (F k).Salt)
    (T : (F k).Table) (ρ : (F k).Seed) (o : (F k).Check → ZMod 2) (j : (F k).Check) :
    pairWithKnown (A.parity.run (k,word (F k).labCode (xj r T ρ j)))
      (word zmod2Code (T.bit η ρ j ((F k).π (xj r T ρ j)) (xj r T ρ j))) (word zmod2Code (o j)) =
        word (both zmod2Code) (tagsO r η T o ρ j) := by
  rw [A.parity.exact, pairWithKnown_exact]
  apply congrArg (word (both zmod2Code))
  funext v
  by_cases hv : v = (F k).π (xj r T ρ j)
  · subst v
    simp [tagsO]
  · simp [tagsO,hv]

def payloadPair (k : ℕ) (label correction value pad other : List Bool) : List Bool :=
  pairWithKnown (chosenWord A k label correction) (A.msgAdd.run (k,value,pad)) other

theorem payloadPair_exact (k : ℕ) (r : (F k).Row → (F k).L) (ζ : (F k).OutSalt)
    (T : (F k).Table) (f5 : (F k).Flight5) (o : Fin (F k).n → (F k).M)
    (v : (F k).Output) (j : Fin (F k).n) :
    payloadPair A k (word (F k).labCode (yj r f5 j)) (word zmod2Code (f5.2 j))
      (word (D k).message (v j)) (word (D k).message (T.out ζ j ((F k).π (yj r f5 j)) (yj r f5 j)))
      (word (D k).message (o j)) = word (both (D k).message) (simF6 r ζ T f5 o v j) := by
  rw [payloadPair, chosenWord_exact, A.msgAdd.exact, pairWithKnown_exact]
  rfl

theorem payloadPair_ppt {α : Type} {i : α ↪ List Bool} {k : α → ℕ}
    {lab correction value pad other : α → List Bool}
    (hk : ComputableInPolyTime k i encUnary) (hl : ComputableInPolyTime lab i encBits)
    (hc : ComputableInPolyTime correction i encBits) (hv : ComputableInPolyTime value i encBits)
    (hp : ComputableInPolyTime pad i encBits) (ho : ComputableInPolyTime other i encBits) :
    ComputableInPolyTime (fun a => payloadPair A (k a) (lab a) (correction a) (value a) (pad a) (other a)) i encBits :=
  pairWithKnown_ppt (chosenWord_ppt A hk hl hc) (A.msgAdd.lift hk hv hp) ho

end QromOT.BatchOT.Global.SimQPT
