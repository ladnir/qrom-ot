import QromOT.Grouped.Certified.Compile.Programs.CheckAux.Tail

/-! # X1p3: `readPad`, `decrypt` and `check` compiled

`Reads.check r d R` (`Grouped/Check.lean`) at `shape k` reads the body digest, the challenge
seed, the tweak, the check columns and the (empty) decryption share, then gathers the
decryption of every group and the tag of every check and returns the verdict (`check_eq`). Its
compiled form, for every fetcher with the canonical gather orders (`hF : F.Orders`,
FOUR-WAY-PLAN3.md §2.1), is

```
Compiled.check F hF hκ r hr d hd R hR :
  Compiled F (fun a => option ((bitsCode (label (κ a))).pi (rawRows (κ a))))
    (fun a => Reads.check (r a) (d a) (R a))
```

with the receiver tape in `State.receiver`, the first-message digest in
`bvCode (batch k).wb` and the response in `Wire.response` (statement of `audit/a3/Gather.lean`,
section `Programs`). The pieces:

* `readPad` at the masked codec is one `.pad` fetch (`LayoutKernel.readPad_output`); it has no
  finite code of its own (its value is a function of a label), so it is compiled inside
  `decrypt` (`CheckAux.decrypt_eq`);
* `Compiled.decrypt` (`CheckAux/Decrypt.lean`): one group, any fetcher;
* `Compiled.checkCore`, `Compiled.checkTail` (`CheckAux/Tail.lean`): the two gathers;
* here: the five fetches (`CheckAux.fetchThen`) and `NoSample.check`.

The fetches are compiled over the index extended by each raw answer word, which the
continuation reads back with the full answer code (`CheckAux.bindD`, as in X1p2a).
-/
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxRecDepth 8192
set_option maxHeartbeats 1600000
set_option synthInstance.maxSize 4096

namespace QromOT.BatchOT.Grouped.Lattice.Certified
open Cslib Cslib.Quantum Cslib.Crypto Cslib.Probability
open Cslib.Crypto.Protocols.UC Cslib.Crypto.Protocols.UC.Quantum
open Turing.MultiTapeTM ComputableInPolyTime
open QromOT.BatchOTq QromOT.BatchOT.Grouped.Shape QromOT.BatchOT.Grouped.Shape.Encoding
open QromOT.BatchOT.Global.CertifiedNetworkPorts (word)
open QromOT.BatchOT.Global.CertifiedPartyUniform (length_word word_prod)
open FS.Growing FourWay
open FourWay.State (receiver)

namespace CheckAux

/-! ### `check` as five fetches and `coreProg` -/

/-- After the `.check` read: the share, then `coreProg`. -/
def stage4 {k : ℕ} (r : (shape k).Receiver) (R : (shape k).Response) (ρ : (batch k).Seed)
    (v : (batch k).TweakVal) (A : (batch k).CheckVal) :
    (shape k).Code (Option ((batch k).Row → (batch k).L)) :=
  Reads.fetch (shape k) .shared () >>= coreProg r R ρ v A

/-- After the `.tweak` read. -/
def stage3 {k : ℕ} (r : (shape k).Receiver) (R : (shape k).Response) (ρ : (batch k).Seed)
    (v : (batch k).TweakVal) : (shape k).Code (Option ((batch k).Row → (batch k).L)) :=
  Reads.fetch (shape k) .check ρ >>= stage4 r R ρ v

/-- After the `.challenge` read. -/
def stage2 {k : ℕ} (r : (shape k).Receiver) (R : (shape k).Response) (ρ : (batch k).Seed) :
    (shape k).Code (Option ((batch k).Row → (batch k).L)) :=
  Reads.fetch (shape k) .tweak ρ >>= stage3 r R ρ

/-- After the `.bind` read. -/
def stage1 {k : ℕ} (r : (shape k).Receiver) (d : BitVec (batch k).wb) (R : (shape k).Response)
    (h : BitVec (batch k).wb) : (shape k).Code (Option ((batch k).Row → (batch k).L)) :=
  Reads.fetch (shape k) .challenge (d, h) >>= stage2 r R

/-- **`check` unfolded**: the five fetches, then `coreProg`. -/
theorem check_eq {k : ℕ} (r : (shape k).Receiver) (d : BitVec (batch k).wb)
    (R : (shape k).Response) :
    Reads.check r d R = Reads.fetch (shape k) .bind R.1 >>= stage1 r d R := rfl

theorem unit_word (k : ℕ) (u : (shape k).Input .shared) : word (inputCode k .shared) u = [] :=
  List.eq_nil_of_length_eq_zero (by rw [length_word]; rfl)

end CheckAux

open CheckAux

/-- **`check` draws no coins.** -/
theorem NoSample.check {k : ℕ} (r : (shape k).Receiver) (d : BitVec (batch k).wb)
    (R : (shape k).Response) : NoSample (Reads.check r d R) := by
  rw [check_eq]
  exact (NoSample.fetch _ _ _).bind fun _ => (NoSample.fetch _ _ _).bind fun _ =>
    (NoSample.fetch _ _ _).bind fun _ => (NoSample.fetch _ _ _).bind fun _ =>
      (NoSample.fetch _ _ _).bind fun _ => NoSample.coreProg _ _ _ _ _ _

/-! ### The compiled `check` -/

section Programs
variable {Op : Type} [DecidableEq Op] {α : Type} {i : α ↪ List Bool} {κ : α → ℕ}

/-- **X1p3: `Reads.check` compiled**, for every fetcher with the canonical gather orders. The
output is `Option (Row → L)`. -/
def Compiled.check (F : Fetcher Op i κ) (hF : F.Orders) (hκ : ComputableInPolyTime κ i encUnary)
    (r : (a : α) → (shape (κ a)).Receiver)
    (hr : ComputableInPolyTime (fun a => word (receiver (κ a)) (r a)) i encBits)
    (d : (a : α) → BitVec (batch (κ a)).wb)
    (hd : ComputableInPolyTime (fun a => word (bvCode (batch (κ a)).wb) (d a)) i encBits)
    (R : (a : α) → (shape (κ a)).Response)
    (hR : ComputableInPolyTime (fun a => word (Wire.response (κ a)) (R a)) i encBits) :
    Compiled F (fun a => QromOT.BatchOT.Global.CertifiedNetworkCodecs.option
        ((bitsCode (label (κ a))).pi (rawRows (κ a))))
      (fun a => Reads.check (r a) (d a) (R a)) :=
  -- the five extended index types and their projections
  have p₁ := ComputableInPolyTime.fst i encBits
  have p₂ := ComputableInPolyTime.fst (encProd i encBits) encBits
  have p₃ := ComputableInPolyTime.fst (encProd (encProd i encBits) encBits) encBits
  have p₄ := ComputableInPolyTime.fst (encProd (encProd (encProd i encBits) encBits) encBits) encBits
  have p₅ := ComputableInPolyTime.fst
    (encProd (encProd (encProd (encProd i encBits) encBits) encBits) encBits) encBits
  have q₂ := p₁.comp p₂
  have q₃ := q₂.comp p₃
  have q₄ := q₃.comp p₄
  have q₅ := q₄.comp p₅
  -- the seed, read at level two
  have hρ := answer_ppt (hκ.comp p₁) .challenge
  Compiled.ofEq F
    (fetchThen F hκ .bind (fun a => (R a).1)
      ((bitsTakeWithInput hR (Wire.width_body.comp hκ)).of_enc_eq fun _ =>
        congrArg encBits (response_body _ _).symm)
      (fun a h => stage1 (r a) (d a) (R a) h)
      (fetchThen (ext F) (hκ.comp p₁) .challenge
        (fun c => (d c.1, fullDec (answerCode (κ c.1) .bind) (answer_full (κ c.1) .bind) c.2))
        ((bitsAppend (hd.comp p₁) (answer_ppt hκ .bind)).of_enc_eq fun _ =>
          congrArg encBits (word_prod _ _ _))
        (fun c ρ => stage2 (r c.1) (R c.1) ρ)
        (fetchThen (ext (ext F)) (hκ.comp q₂) .tweak
          (fun c => fullDec (answerCode (κ c.1.1) .challenge) (answer_full (κ c.1.1) .challenge) c.2)
          hρ
          (fun c v => stage3 (r c.1.1) (R c.1.1)
            (fullDec (answerCode (κ c.1.1) .challenge) (answer_full (κ c.1.1) .challenge) c.2) v)
          (fetchThen (ext (ext (ext F))) (hκ.comp q₃) .check
            (fun c => fullDec (answerCode (κ c.1.1.1) .challenge)
              (answer_full (κ c.1.1.1) .challenge) c.1.2)
            (hρ.comp p₃)
            (fun c A => stage4 (r c.1.1.1) (R c.1.1.1)
              (fullDec (answerCode (κ c.1.1.1) .challenge) (answer_full (κ c.1.1.1) .challenge) c.1.2)
              (fullDec (answerCode (κ c.1.1.1) .tweak) (answer_full (κ c.1.1.1) .tweak) c.2) A)
            (fetchThen (ext (ext (ext (ext F)))) (hκ.comp q₄) .shared (fun _ => ())
              ((ComputableInPolyTime.const ([] : List Bool)).of_enc_eq fun _ =>
                congrArg encBits (unit_word _ ()))
              (fun c DU => coreProg (r c.1.1.1.1) (R c.1.1.1.1)
                (fullDec (answerCode (κ c.1.1.1.1) .challenge)
                  (answer_full (κ c.1.1.1.1) .challenge) c.1.1.2)
                (fullDec (answerCode (κ c.1.1.1.1) .tweak) (answer_full (κ c.1.1.1.1) .tweak) c.1.2)
                (fullDec (answerCode (κ c.1.1.1.1) .check) (answer_full (κ c.1.1.1.1) .check) c.2)
                DU)
              (Compiled.checkCore (ext (ext (ext (ext (ext F)))))
                (ext_orders (ext_orders (ext_orders (ext_orders (ext_orders hF)))))
                (hκ.comp q₅)
                (fun c => r c.1.1.1.1.1) (hr.comp q₅) (fun c => R c.1.1.1.1.1) (hR.comp q₅)
                (fun c => fullDec (answerCode (κ c.1.1.1.1.1) .challenge)
                  (answer_full (κ c.1.1.1.1.1) .challenge) c.1.1.1.2)
                (hρ.comp (p₃.comp (p₄.comp p₅)))
                (fun c => fullDec (answerCode (κ c.1.1.1.1.1) .tweak)
                  (answer_full (κ c.1.1.1.1.1) .tweak) c.1.1.2)
                ((answer_ppt (hκ.comp q₂) .tweak).comp (p₄.comp p₅))
                (fun c => fullDec (answerCode (κ c.1.1.1.1.1) .check)
                  (answer_full (κ c.1.1.1.1.1) .check) c.1.2)
                ((answer_ppt (hκ.comp q₃) .check).comp p₅)
                (fun c => fullDec (answerCode (κ c.1.1.1.1.1) .shared)
                  (answer_full (κ c.1.1.1.1.1) .shared) c.2)))))))
    fun a => (check_eq (r a) (d a) (R a)).symm

end Programs

end QromOT.BatchOT.Grouped.Lattice.Certified
