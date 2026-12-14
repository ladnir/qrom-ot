import QromOT.Efficiency.Honest.Field
import QromOT.Efficiency.Simulator.PackedVector

/-! Exact row arithmetic with the actual values read from the staged table. -/

noncomputable section
set_option backward.isDefEq.respectTransparency false
namespace QromOT.BatchOT.Global.HonestQPTField

open Cslib Cslib.Crypto.Protocols.UC Cslib.Crypto.Protocols.UC.Quantum
open Turing.MultiTapeTM ComputableInPolyTime
open QromOT.BatchOT QromOT.BatchOTq CertifiedNetworkPorts

variable {F : ℕ → Params} {D : ∀ k, CertifiedNetworkCodecs.Fields (F k)}

/-- Pack the first-flight row after reading its F and H cells. -/
def hiddenRow (A : Algebra F D) (k : ℕ) (bit key fval z d hval : Word) : Word :=
  let t := A.keySub.run (k,key,fval)
  let mask := A.padAdd.run (k,z,hval)
  if branch bit then t ++ mask ++ d else t ++ d ++ mask

theorem hiddenRow_exact (A : Algebra F D) (k : ℕ) (f : ZMod 2 → (F k).Pad → (F k).Key)
    (h : ZMod 2 → (F k).Key → (F k).Pad → (F k).Pad) (b : ZMod 2)
    (key : (F k).Key) (z d : (F k).Pad) :
    hiddenRow A k (word zmod2Code b) (word (F k).keyCode key) (word (F k).keyCode (f b z))
      (word (F k).padCode z) (word (F k).padCode d)
      (word (F k).padCode (h b (key - f b z) d)) =
      word ((F k).keyCode.prod ((F k).padCode.pi 2)) ((F k).hideKey f h b key z d) := by
  rw [CertifiedPartyUniform.word_prod]
  rw [SimQPT.packed_vector]
  have hr : List.finRange 2 = [0,1] := by decide
  rw [hr]
  simp only [hiddenRow,A.keySub.exact,A.padAdd.exact,branch_word,Params.hideKey]
  have h01 : (0 : Fin 2) ≠ 1 := by decide
  have h10 : (1 : Fin 2) ≠ 0 := by decide
  fin_cases b <;> simp [h01,h10,List.append_assoc]

theorem hiddenRow_lift (A : Algebra F D)
    {α : Type} {input : α ↪ Word} {k : α → ℕ} {b key f z d h : α → Word}
    (hk : ComputableInPolyTime k input encUnary) (hb : ComputableInPolyTime b input encBits)
    (hkey : ComputableInPolyTime key input encBits) (hf : ComputableInPolyTime f input encBits)
    (hz : ComputableInPolyTime z input encBits) (hd : ComputableInPolyTime d input encBits)
    (hh : ComputableInPolyTime h input encBits) :
    ComputableInPolyTime (fun x => hiddenRow A (k x) (b x) (key x) (f x) (z x) (d x) (h x))
      input encBits := by
  let t := A.keySub.lift hk hkey hf
  let mask := A.padAdd.lift hk hz hh
  exact (branch_lift hb).ite (bitsAppend (bitsAppend t mask) hd) (bitsAppend (bitsAppend t hd) mask)

/-- The address-F argument of an opened key uses the other branch's pad. -/
def openedPad (A : Algebra F D) (k : ℕ) (branchWord d0 d1 hval : Word) : Word :=
  A.padAdd.run (k,if branch branchWord then d0 else d1,hval)

theorem openedPad_exact (A : Algebra F D) (k : ℕ) (pads : ZMod 2 → (F k).Pad)
    (b : ZMod 2) (h : (F k).Pad) :
    openedPad A k (word zmod2Code b) (word (F k).padCode (pads 0)) (word (F k).padCode (pads 1))
      (word (F k).padCode h) = word (F k).padCode (pads (b+1) + h) := by
  rw [openedPad,branch_word]
  by_cases hb : b = 1
  · subst b
    have hz : (1 : ZMod 2) + 1 = 0 := by decide
    simp only [decide_true,ite_true,A.padAdd.exact,hz]
  · have hz : b = 0 := by
      have hc : ∀ a : ZMod 2, a = 0 ∨ a = 1 := by decide
      exact (hc b).resolve_right hb
    subst b
    have hn : (0 : ZMod 2) ≠ 1 := by decide
    simp only [hn,decide_false,Bool.false_eq_true,ite_false,A.padAdd.exact,zero_add]

theorem openedPad_lift (A : Algebra F D)
    {α : Type} {input : α ↪ Word} {k : α → ℕ} {b d0 d1 h : α → Word}
    (hk : ComputableInPolyTime k input encUnary) (hb : ComputableInPolyTime b input encBits)
    (h0 : ComputableInPolyTime d0 input encBits) (h1 : ComputableInPolyTime d1 input encBits)
    (hh : ComputableInPolyTime h input encBits) :
    ComputableInPolyTime (fun x => openedPad A (k x) (b x) (d0 x) (d1 x) (h x)) input encBits :=
  A.padAdd.lift hk ((branch_lift hb).ite h0 h1) hh

/-- At the F cell selected by the H reply, the remaining sender key operation
is the single key-group addition. -/
theorem openedKey_exact (A : Algebra F D) (k : ℕ) (t : (F k).Key)
    (pads : ZMod 2 → (F k).Pad) (b : ZMod 2)
    (f : ZMod 2 → (F k).Pad → (F k).Key)
    (h : ZMod 2 → (F k).Key → (F k).Pad → (F k).Pad) :
    A.keyAdd.run (k,word (F k).keyCode t,
      word (F k).keyCode (f b (pads (b+1) + h b t (pads b)))) =
        word (F k).keyCode ((F k).openKey f h (t,pads) b) := A.keyAdd.exact k _ _

theorem receiverLabel_exact (A : Algebra F D) (k : ℕ) (T : (F k).Table)
    (r : RecvCoins (F k)) (ρ : (F k).Seed) (p : (F k).Packet) (i : (F k).Row) :
    addMasked A k (word (F k).labCode ((F k).dec T.shared ((F k).secret (r.key i))
      (p.2.2.2 i) (r.b i) ((F k).offset p.2.1 p.2.2.1 (r.b i)))) (word zmod2Code (r.b i))
        (word (F k).labCode (T.gamma ρ)) = word (F k).labCode (Receiver.labels T r ρ p i) :=
  addMasked_word A k _ _ _

end QromOT.BatchOT.Global.HonestQPTField
