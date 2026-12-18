import QromOT.Grouped.Certified.Compile.Programs.SimReadsAux.SplitTail
import QromOT.Grouped.Certified.Compile.Programs.Body

/-! # X1s1: the fetch chain of the split response

`Reads.split s k h noise` is the fetch chain (with `tweak v = P.tweak v`)

```
split            = fetch .first k            >>= fun d => restChallenge d
restChallenge d  = fetch .challenge (d, h)   >>= fun ρ => restTweak ρ
restTweak ρ      = fetch .tweak ρ            >>= fun v => restBody ρ v
restBody ρ v     = makeBody s k (tweak v)    >>= fun L => restCheck L ρ
restCheck L ρ    = fetch .check ρ            >>= fun A => restTag L ρ A   (SplitTail)
```

Each stage is compiled for every fetcher with the orders and every family of arguments with
polynomial-time code words; the next stage is compiled over the index extended by the answer
word, at the decoded answer (`ReplyAux.fetchThen`, `ReplyAux.bindFull`). The body is X1p2a's
`Compiled.makeBody` at the label `P.tweak v` (word `LinearWord.tweakWord`).
-/
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1600000
set_option synthInstance.maxSize 4096

namespace QromOT.BatchOT.Grouped.Lattice.Certified.SimReadsAux
open Cslib Cslib.Quantum Cslib.Crypto Cslib.Probability
open Cslib.Crypto.Protocols.UC Cslib.Crypto.Protocols.UC.Quantum
open Turing.MultiTapeTM
open QromOT.BatchOTq QromOT.BatchOT.Grouped.Shape QromOT.BatchOT.Grouped.Shape.Encoding
open QromOT.BatchOT.Global.SimQPT (WordStage)
open QromOT.BatchOT.Global.CertifiedNetworkPorts (word)
open QromOT.BatchOT.Global.CertifiedPartyUniform (word_prod)
open FS.Growing FourWay
open FourWay.LinearWord (tweakWord tweakWord_ppt tweakWord_exact)
open ReplyAux (ext fullDec fullDec_ppt bindFull fetchThen answerDec_ppt)

/-! ### The remaining programs -/

/-- After the tweak answer and the body. -/
abbrev restCheck (k : ℕ) (s : (shape k).Sender) (noise : (batch k).Check → ZMod 2)
    (L : (shape k).Body) (ρ : (shape k).Answer .challenge) : (shape k).Code (shape k).Response :=
  Reads.fetch (shape k) .check ρ >>= restTag k s noise L ρ

/-- After the tweak answer. -/
abbrev restBody (k : ℕ) (s : (shape k).Sender) (f : (shape k).First)
    (noise : (batch k).Check → ZMod 2) (ρ : (shape k).Answer .challenge)
    (v : (shape k).Answer .tweak) : (shape k).Code (shape k).Response :=
  Reads.makeBody s f ((batch k).tweak v) >>= fun L => restCheck k s noise L ρ

/-- After the challenge. -/
abbrev restTweak (k : ℕ) (s : (shape k).Sender) (f : (shape k).First)
    (noise : (batch k).Check → ZMod 2) (ρ : (shape k).Answer .challenge) :
    (shape k).Code (shape k).Response :=
  Reads.fetch (shape k) .tweak ρ >>= restBody k s f noise ρ

/-- After the first-message digest. -/
abbrev restChallenge (k : ℕ) (s : (shape k).Sender) (f : (shape k).First) (h : BitVec (batch k).wb)
    (noise : (batch k).Check → ZMod 2) (d : (shape k).Answer .first) :
    (shape k).Code (shape k).Response :=
  Reads.fetch (shape k) .challenge (d, h) >>= restTweak k s f noise

/-- **The split response is the fetch chain.** -/
theorem split_eq (k : ℕ) (s : (shape k).Sender) (f : (shape k).First) (h : BitVec (batch k).wb)
    (noise : (batch k).Check → ZMod 2) :
    Reads.split s f h noise = Reads.fetch (shape k) .first f >>= restChallenge k s f h noise := rfl

/-! ### The compiled stages -/

section Stages
variable {Op : Type} [DecidableEq Op] {α : Type} {i : α ↪ List Bool} {κ : α → ℕ}
  (F : Fetcher Op i κ) (hF : F.Orders) (hκ : ComputableInPolyTime κ i encUnary)
  (s : (a : α) → (shape (κ a)).Sender)
  (hs : ComputableInPolyTime (fun a => word (State.sender (κ a)) (s a)) i encBits)
  (f : (a : α) → (shape (κ a)).First)
  (hf : ComputableInPolyTime (fun a => word (Wire.first (κ a)) (f a)) i encBits)
  (noise : (a : α) → (batch (κ a)).Check → ZMod 2)
  (hnoise : ComputableInPolyTime (fun a => word (bitsCode (count (κ a))) (noise a)) i encBits)

local notation "fst" => ComputableInPolyTime.fst i encBits

/-- The check fetch and the known tags. -/
def stageCheck (L : (a : α) → (shape (κ a)).Body)
    (hL : ComputableInPolyTime (fun a => word (Wire.body (κ a)) (L a)) i encBits)
    (ρ : (a : α) → (shape (κ a)).Answer .challenge)
    (hρ : ComputableInPolyTime (fun a => word (answerCode (κ a) .challenge) (ρ a)) i encBits) :
    Compiled F (fun a => Wire.response (κ a))
      (fun a => restCheck (κ a) (s a) (noise a) (L a) (ρ a)) :=
  have hκ₁ := hκ.comp fst
  have hs₁ := hs.comp fst
  have hn₁ := hnoise.comp fst
  have hL₁ := hL.comp fst
  have hρ₁ := hρ.comp fst
  fetchThen F hκ .check ρ hρ (fun a A => restTag (κ a) (s a) (noise a) (L a) (ρ a) A)
    (splitTail (ext F) (hF.comap _ _ _) hκ₁ (fun b => s b.1) hs₁ (fun b => noise b.1) hn₁
      (fun b => L b.1) hL₁ (fun b => ρ b.1) hρ₁
      (fun b => fullDec (answerCode (κ b.1) .check) (answer_full (κ b.1) .check) b.2)
      (answerDec_ppt hκ .check))

/-- The body at the tweak label. -/
def stageBody (ρ : (a : α) → (shape (κ a)).Answer .challenge)
    (hρ : ComputableInPolyTime (fun a => word (answerCode (κ a) .challenge) (ρ a)) i encBits)
    (v : (a : α) → (shape (κ a)).Answer .tweak)
    (hv : ComputableInPolyTime (fun a => word (answerCode (κ a) .tweak) (v a)) i encBits) :
    Compiled F (fun a => Wire.response (κ a))
      (fun a => restBody (κ a) (s a) (f a) (noise a) (ρ a) (v a)) :=
  have hκ₁ := hκ.comp fst
  have hs₁ := hs.comp fst
  have hn₁ := hnoise.comp fst
  have hρ₁ := hρ.comp fst
  have hδ : ComputableInPolyTime (fun a => word (bitsCode (label (κ a))) ((batch (κ a)).tweak (v a)))
      i encBits :=
    (tweakWord_ppt hv).of_enc_eq fun a => congrArg encBits (tweakWord_exact (κ a) (v a)).symm
  have hL : ComputableInPolyTime (fun b : α × List Bool =>
      word (Wire.body (κ b.1)) (fullDec (Wire.body (κ b.1)) (Wire.full_body (κ b.1)) b.2))
      (encProd i encBits) encBits :=
    fullDec_ppt Wire.width_body Wire.full_body hκ₁ (ComputableInPolyTime.snd i encBits)
  bindFull F (Compiled.makeBody F hF hκ s hs f hf (fun a => (batch (κ a)).tweak (v a)) hδ)
    (fun a => Wire.full_body (κ a))
    (fun a L => restCheck (κ a) (s a) (noise a) L (ρ a))
    (stageCheck (ext F) (hF.comap _ _ _) hκ₁ (fun b => s b.1) hs₁ (fun b => noise b.1) hn₁
      (fun b => fullDec (Wire.body (κ b.1)) (Wire.full_body (κ b.1)) b.2) hL
      (fun b => ρ b.1) hρ₁)

/-- The tweak fetch. -/
def stageTweak (ρ : (a : α) → (shape (κ a)).Answer .challenge)
    (hρ : ComputableInPolyTime (fun a => word (answerCode (κ a) .challenge) (ρ a)) i encBits) :
    Compiled F (fun a => Wire.response (κ a))
      (fun a => restTweak (κ a) (s a) (f a) (noise a) (ρ a)) :=
  have hκ₁ := hκ.comp fst
  have hs₁ := hs.comp fst
  have hf₁ := hf.comp fst
  have hn₁ := hnoise.comp fst
  have hρ₁ := hρ.comp fst
  fetchThen F hκ .tweak ρ hρ (fun a v => restBody (κ a) (s a) (f a) (noise a) (ρ a) v)
    (stageBody (ext F) (hF.comap _ _ _) hκ₁ (fun b => s b.1) hs₁ (fun b => f b.1) hf₁
      (fun b => noise b.1) hn₁ (fun b => ρ b.1) hρ₁
      (fun b => fullDec (answerCode (κ b.1) .tweak) (answer_full (κ b.1) .tweak) b.2)
      (answerDec_ppt hκ .tweak))

/-- The challenge fetch. -/
def stageChallenge (h : (a : α) → BitVec (batch (κ a)).wb)
    (hh : ComputableInPolyTime (fun a => word (bvCode (batch (κ a)).wb) (h a)) i encBits)
    (d : (a : α) → (shape (κ a)).Answer .first)
    (hd : ComputableInPolyTime (fun a => word (answerCode (κ a) .first) (d a)) i encBits) :
    Compiled F (fun a => Wire.response (κ a))
      (fun a => restChallenge (κ a) (s a) (f a) (h a) (noise a) (d a)) :=
  have hκ₁ := hκ.comp fst
  have hs₁ := hs.comp fst
  have hf₁ := hf.comp fst
  have hn₁ := hnoise.comp fst
  have hx : ComputableInPolyTime (fun a => word (inputCode (κ a) .challenge) (d a, h a)) i
      encBits :=
    (ComputableInPolyTime.bitsAppend hd hh).of_enc_eq fun a =>
      congrArg encBits (word_prod (answerCode (κ a) .first) (answerCode (κ a) .bind) (d a, h a))
  fetchThen F hκ .challenge (fun a => (d a, h a)) hx
    (fun a ρ => restTweak (κ a) (s a) (f a) (noise a) ρ)
    (stageTweak (ext F) (hF.comap _ _ _) hκ₁ (fun b => s b.1) hs₁ (fun b => f b.1) hf₁
      (fun b => noise b.1) hn₁
      (fun b => fullDec (answerCode (κ b.1) .challenge) (answer_full (κ b.1) .challenge) b.2)
      (answerDec_ppt hκ .challenge))

/-- The first-message fetch. -/
def stageFirst (h : (a : α) → BitVec (batch (κ a)).wb)
    (hh : ComputableInPolyTime (fun a => word (bvCode (batch (κ a)).wb) (h a)) i encBits) :
    Compiled F (fun a => Wire.response (κ a))
      (fun a => Reads.fetch (shape (κ a)) .first (f a) >>=
        restChallenge (κ a) (s a) (f a) (h a) (noise a)) :=
  have hκ₁ := hκ.comp fst
  have hs₁ := hs.comp fst
  have hf₁ := hf.comp fst
  have hn₁ := hnoise.comp fst
  have hh₁ := hh.comp fst
  fetchThen F hκ .first f hf (fun a d => restChallenge (κ a) (s a) (f a) (h a) (noise a) d)
    (stageChallenge (ext F) (hF.comap _ _ _) hκ₁ (fun b => s b.1) hs₁ (fun b => f b.1) hf₁
      (fun b => noise b.1) hn₁ (fun b => h b.1) hh₁
      (fun b => fullDec (answerCode (κ b.1) .first) (answer_full (κ b.1) .first) b.2)
      (answerDec_ppt hκ .first))

end Stages

end QromOT.BatchOT.Grouped.Lattice.Certified.SimReadsAux
