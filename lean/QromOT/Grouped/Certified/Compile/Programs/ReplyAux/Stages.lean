import QromOT.Grouped.Certified.Compile.Programs.ReplyAux.Tail
import QromOT.Grouped.Reply

/-! # X1p2b: the fetch chain of the reply after the body

`Reads.reply s k` is `makeBody s k s.difference.val >>= restFirst`, where (with `δ` the tweaked
difference)

```
restFirst L     = fetch .first k     >>= fun d => restBind L d
restBind L d    = fetch .bind L      >>= fun h => restChallenge L d h
restChallenge   = fetch .challenge (d, h) >>= fun ρ => restTweak L ρ
restTweak L ρ   = fetch .tweak ρ     >>= fun v => restCheck L ρ v
restCheck L ρ v = fetch .check ρ     >>= fun A => ReplyAux.tail (tags, then `((L, tags), δ)`)
```

Each stage is compiled for every fetcher with the orders and every family of arguments with
polynomial-time code words, by `ReplyAux.fetchThen`: the next stage is compiled over the index
extended by the answer word, at the decoded answer (`fullDec`, `answerDec_ppt`). The input words
of the fetches are the code words of the arguments: `inputCode k .first = Wire.first k`, the
`.bind` input word is the `Wire.body k` word, the `.challenge` input word is the concatenation of
the two digests, and the `.tweak`, `.check` inputs are the challenge answer.
-/
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1600000
set_option synthInstance.maxSize 4096

namespace QromOT.BatchOT.Grouped.Lattice.Certified.ReplyAux
open Cslib Cslib.Quantum Cslib.Crypto Cslib.Probability
open Cslib.Crypto.Protocols.UC Cslib.Crypto.Protocols.UC.Quantum
open Turing.MultiTapeTM
open QromOT.BatchOTq QromOT.BatchOT.Grouped.Shape QromOT.BatchOT.Grouped.Shape.Encoding
open QromOT.BatchOT.Global.SimQPT (WordStage)
open QromOT.BatchOT.Global.CertifiedNetworkPorts (word)
open QromOT.BatchOT.Global.CertifiedPartyUniform (word_prod)
open FS.Growing FourWay

/-! ### The remaining programs -/

/-- After the check answer. -/
abbrev restTag (k : ℕ) (s : (shape k).Sender) (L : (shape k).Body)
    (ρ : (shape k).Answer .challenge) (v : (shape k).Answer .tweak)
    (A : (shape k).Answer .check) : (shape k).Code ((shape k).Response × (batch k).L) := do
  let δ := tagDelta k s v
  let tags ← Reads.gather (shape k).enumCheck fun j => Reads.gather Reads.bitEnum fun b =>
    tagRead k s ρ A δ j b
  return ((L, tags), δ)

/-- After the tweak answer. -/
abbrev restCheck (k : ℕ) (s : (shape k).Sender) (L : (shape k).Body)
    (ρ : (shape k).Answer .challenge) (v : (shape k).Answer .tweak) :
    (shape k).Code ((shape k).Response × (batch k).L) :=
  Reads.fetch (shape k) .check ρ >>= restTag k s L ρ v

/-- After the challenge. -/
abbrev restTweak (k : ℕ) (s : (shape k).Sender) (L : (shape k).Body)
    (ρ : (shape k).Answer .challenge) : (shape k).Code ((shape k).Response × (batch k).L) :=
  Reads.fetch (shape k) .tweak ρ >>= restCheck k s L ρ

/-- After the two digests. -/
abbrev restChallenge (k : ℕ) (s : (shape k).Sender) (L : (shape k).Body)
    (d : (shape k).Answer .first) (h : (shape k).Answer .bind) :
    (shape k).Code ((shape k).Response × (batch k).L) :=
  Reads.fetch (shape k) .challenge (d, h) >>= restTweak k s L

/-- After the first-message digest. -/
abbrev restBind (k : ℕ) (s : (shape k).Sender) (L : (shape k).Body)
    (d : (shape k).Answer .first) : (shape k).Code ((shape k).Response × (batch k).L) :=
  Reads.fetch (shape k) .bind L >>= restChallenge k s L d

/-- After the body. -/
abbrev restFirst (k : ℕ) (s : (shape k).Sender) (f : (shape k).First) (L : (shape k).Body) :
    (shape k).Code ((shape k).Response × (batch k).L) :=
  Reads.fetch (shape k) .first f >>= restBind k s L

/-- **The reply is the body followed by the fetch chain.** -/
theorem reply_eq (k : ℕ) (s : (shape k).Sender) (f : (shape k).First) :
    Reads.reply s f = Reads.makeBody s f s.difference.val >>= restFirst k s f := rfl

/-! ### The compiled stages -/

section Stages
variable {Op : Type} [DecidableEq Op] {α : Type} {i : α ↪ List Bool} {κ : α → ℕ}
  (F : Fetcher Op i κ) (hF : F.Orders) (hκ : ComputableInPolyTime κ i encUnary)
  (s : (a : α) → (shape (κ a)).Sender)
  (hs : ComputableInPolyTime (fun a => word (State.sender (κ a)) (s a)) i encBits)
  (L : (a : α) → (shape (κ a)).Body)
  (hL : ComputableInPolyTime (fun a => word (Wire.body (κ a)) (L a)) i encBits)

/-- The output code of the reply. -/
abbrev replyCode (k : ℕ) : BitCode ((shape k).Response × (batch k).L) :=
  (Wire.response k).prod (bitsCode (label k))

local notation "fst" => ComputableInPolyTime.fst i encBits

/-- The check fetch and the tags. -/
def stageCheck (ρ : (a : α) → (shape (κ a)).Answer .challenge)
    (hρ : ComputableInPolyTime (fun a => word (answerCode (κ a) .challenge) (ρ a)) i encBits)
    (v : (a : α) → (shape (κ a)).Answer .tweak)
    (hv : ComputableInPolyTime (fun a => word (answerCode (κ a) .tweak) (v a)) i encBits) :
    Compiled F (fun a => replyCode (κ a)) (fun a => restCheck (κ a) (s a) (L a) (ρ a) (v a)) :=
  fetchThen F hκ .check ρ hρ (fun a A => restTag (κ a) (s a) (L a) (ρ a) (v a) A)
    (tail (ext F) (hF.comap _ _ _) (hκ.comp fst) (fun b => s b.1) (hs.comp fst)
      (fun b => ρ b.1) (hρ.comp fst) (fun b => v b.1) (hv.comp fst)
      (fun b => fullDec (answerCode (κ b.1) .check) (answer_full (κ b.1) .check) b.2)
      (answerDec_ppt hκ .check) (fun b => L b.1) (hL.comp fst))

/-- The tweak fetch. -/
def stageTweak (ρ : (a : α) → (shape (κ a)).Answer .challenge)
    (hρ : ComputableInPolyTime (fun a => word (answerCode (κ a) .challenge) (ρ a)) i encBits) :
    Compiled F (fun a => replyCode (κ a)) (fun a => restTweak (κ a) (s a) (L a) (ρ a)) :=
  fetchThen F hκ .tweak ρ hρ (fun a v => restCheck (κ a) (s a) (L a) (ρ a) v)
    (stageCheck (ext F) (hF.comap _ _ _) (hκ.comp fst) (fun b => s b.1) (hs.comp fst)
      (fun b => L b.1) (hL.comp fst) (fun b => ρ b.1) (hρ.comp fst)
      (fun b => fullDec (answerCode (κ b.1) .tweak) (answer_full (κ b.1) .tweak) b.2)
      (answerDec_ppt hκ .tweak))

/-- The challenge fetch. -/
def stageChallenge (d : (a : α) → (shape (κ a)).Answer .first)
    (hd : ComputableInPolyTime (fun a => word (answerCode (κ a) .first) (d a)) i encBits)
    (h : (a : α) → (shape (κ a)).Answer .bind)
    (hh : ComputableInPolyTime (fun a => word (answerCode (κ a) .bind) (h a)) i encBits) :
    Compiled F (fun a => replyCode (κ a)) (fun a => restChallenge (κ a) (s a) (L a) (d a) (h a)) :=
  fetchThen F hκ .challenge (fun a => (d a, h a))
    (by
      have e : (fun a => word (inputCode (κ a) .challenge) (d a, h a)) =
          fun a => word (answerCode (κ a) .first) (d a) ++ word (answerCode (κ a) .bind) (h a) :=
        funext fun a => word_prod _ _ (d a, h a)
      rw [e]
      exact ComputableInPolyTime.bitsAppend hd hh)
    (fun a ρ => restTweak (κ a) (s a) (L a) ρ)
    (stageTweak (ext F) (hF.comap _ _ _) (hκ.comp fst) (fun b => s b.1) (hs.comp fst)
      (fun b => L b.1) (hL.comp fst)
      (fun b => fullDec (answerCode (κ b.1) .challenge) (answer_full (κ b.1) .challenge) b.2)
      (answerDec_ppt hκ .challenge))

/-- The body fetch. -/
def stageBind (d : (a : α) → (shape (κ a)).Answer .first)
    (hd : ComputableInPolyTime (fun a => word (answerCode (κ a) .first) (d a)) i encBits) :
    Compiled F (fun a => replyCode (κ a)) (fun a => restBind (κ a) (s a) (L a) (d a)) :=
  fetchThen F hκ .bind L hL (fun a h => restChallenge (κ a) (s a) (L a) (d a) h)
    (stageChallenge (ext F) (hF.comap _ _ _) (hκ.comp fst) (fun b => s b.1) (hs.comp fst)
      (fun b => L b.1) (hL.comp fst) (fun b => d b.1) (hd.comp fst)
      (fun b => fullDec (answerCode (κ b.1) .bind) (answer_full (κ b.1) .bind) b.2)
      (answerDec_ppt hκ .bind))

/-- The first-message fetch. -/
def stageFirst (f : (a : α) → (shape (κ a)).First)
    (hf : ComputableInPolyTime (fun a => word (Wire.first (κ a)) (f a)) i encBits) :
    Compiled F (fun a => replyCode (κ a)) (fun a => restFirst (κ a) (s a) (f a) (L a)) :=
  fetchThen F hκ .first f hf (fun a d => restBind (κ a) (s a) (L a) d)
    (stageBind (ext F) (hF.comap _ _ _) (hκ.comp fst) (fun b => s b.1) (hs.comp fst)
      (fun b => L b.1) (hL.comp fst)
      (fun b => fullDec (answerCode (κ b.1) .first) (answer_full (κ b.1) .first) b.2)
      (answerDec_ppt hκ .first))

end Stages

end QromOT.BatchOT.Grouped.Lattice.Certified.ReplyAux
