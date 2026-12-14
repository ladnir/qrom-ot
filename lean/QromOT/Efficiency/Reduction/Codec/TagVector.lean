import QromOT.Efficiency.Reduction.Codec.CheckAggregate

namespace QromOT.BatchOT.Global.CertifiedFixedCodec

open Cslib Cslib.Crypto.Protocols.UC.Quantum
open QromOT.BatchOTq AuthenticatedLayout CertifiedNetworkCodecs CertifiedNetworkPorts HonestQPTField
open HonestQPTTags HonestQPTAddrWord
open HonestQPTState (TapeFields rows)
open HonestQPTFrame (FieldWidths)
open HonestQPTFirst (LocalWidths)
open Turing.MultiTapeTM ComputableInPolyTime

variable {Sid : Type} [Session Sid] {F : ℕ → Params}
  {T : ∀ k, TapeFields (F k)} {D : ∀ k, Fields (F k)}

def fixedTagsOK {X : Type} (sid : Sid) (eval : X → Word → Word) (x : X)
    (A : Algebra F D) (B : Crypto F D T) (I : CheckIndex F D) (k : ℕ)
    (salt seed exp labels tags : Word) : Bool :=
  (List.range (Fintype.card (F k).Check)).all fun j => fixedCheckItem sid eval x A B I k j salt seed exp labels tags

theorem fixedTagsOK_lift {X Y : Type} {enc : X ↪ Word} {i : Y ↪ Word}
    (sid : Sid) {eval : X → Word → Word}
    (heval : ComputableInPolyTime (Function.uncurry eval) (encProd enc encBits) encBits)
    (A : Algebra F D) (B : Crypto F D T) (I : CheckIndex F D) (w : FieldWidths F D T)
    (aw : ComputableInPolyTime (fun k => GlobalLayout.addressBits (F k) Sid) encUnary encUnary)
    (nw : ComputableInPolyTime (fun k => (F k).w) encUnary encUnary) (wa : LocalWidths F)
    {x : Y → X} {k : Y → ℕ} {salt seed exp labels tags : Y → Word}
    (hx : ComputableInPolyTime x i enc) (hk : ComputableInPolyTime k i encUnary)
    (ho : ComputableInPolyTime salt i encBits) (hs : ComputableInPolyTime seed i encBits)
    (he : ComputableInPolyTime exp i encBits) (hl : ComputableInPolyTime labels i encBits)
    (ht : ComputableInPolyTime tags i encBits) :
    ComputableInPolyTime (fun y => fixedTagsOK sid eval (x y) A B I (k y)
      (salt y) (seed y) (exp y) (labels y) (tags y)) i encBool := by
  let p := fst i encUnary
  exact allWithInput (ComputableInPolyTime.range.comp (w.checks.comp hk))
    (test := fun y j => fixedCheckItem sid eval (x y) A B I (k y) j (salt y) (seed y)
      (exp y) (labels y) (tags y))
    (fixedCheckItem_lift sid heval A B I w aw nw wa (hx.comp p) (hk.comp p) (snd i encUnary)
      (ho.comp p) (hs.comp p) (he.comp p) (hl.comp p) (ht.comp p))

theorem fixedTagsOK_exact {X : Type} (sid : Sid) (eval : X → Word → Word) (x : X)
    (A : Algebra F D) (B : Crypto F D T) (I : CheckIndex F D) (k : ℕ)
    (tab : Sid → FixedTables.Tables (F k))
    (exactEval : ∀ a : Key (F k), eval x (List.ofFn (encodeAddress sid a)) =
      List.ofFn (encodeAnswer (Sid := Sid) a (readTables tab (sid,a))))
    (r : RecvCoins (F k)) (ρ : (F k).Seed) (f : (F k).Flight4) :
    let bank := (tab sid).main
    let labels := Receiver.labels bank r ρ f.1
    fixedTagsOK sid eval x A B I k (word (F k).saltCode f.1.1) (word (F k).seedCode ρ)
      (mainWord (F k) .checkExp (bank ⟨.checkExp,ρ⟩))
      (word (rows (F k) (F k).labCode) labels) (word (tagVector (F k) (D k)) f.2) =
    Receiver.checksPass bank r ρ f := by
  dsimp only [fixedTagsOK,Receiver.checksPass]
  apply Bool.eq_iff_iff.mpr
  rw [List.all_eq_true,decide_eq_true_eq]
  constructor
  · intro h j
    have hj := h ((D k).checks j).val (List.mem_range.mpr ((D k).checks j).isLt)
    rwa [fixedCheckItem_exact sid eval x A B I k tab exactEval r ρ f j,decide_eq_true_eq] at hj
  · intro h j hj
    let l := (D k).checks.symm ⟨j,List.mem_range.mp hj⟩
    have hl : ((D k).checks l).val = j := congrArg Fin.val (Equiv.apply_symm_apply _ _)
    rw [← hl, fixedCheckItem_exact sid eval x A B I k tab exactEval r ρ f l,decide_eq_true_eq]
    exact h l

end QromOT.BatchOT.Global.CertifiedFixedCodec
