import QromOT.Grouped.Certified.Compile.Programs.ReplyAux.Stages

/-! # X1p2b: the compiled reply

`Compiled.reply` compiles the honest sender's reply program `Reads.reply s k` (round 2) for every
fetcher `F` with the canonical gather orders `hF : F.Orders`, every polynomial-time parameter
`κ`, and every sender tape `s` and first message `k` with polynomial-time code words. The output
code is `(Wire.response k).prod (bitsCode (label k))`: the response word followed by the tweaked
difference.

The body program `Reads.makeBody s k s.difference.val` is compiled by X1p2a; following
FOUR-WAY-PLAN3.md §4 its compiled form is the explicit argument `body`, with output code
`Wire.body k`. `differenceVal_ppt` supplies the code word of the difference argument
`s.difference.val` that the compiled body takes.

Structure (`ReplyAux`): `bindFull` sequences the body with the fetch chain `stageFirst`
(`.first`, `.bind`, `.challenge`, `.tweak`, `.check`), each stage compiled over the index
extended by the answer word at the decoded answer, ending in the nested tag gather
(`Compiled.gather₂`, orders `finEnum (count k)` and `finEnum 2`) and the output map (`tail`).

`NoSample.reply`: the reply draws no coins when the body does.

Statement: `audit/a3/Gather.lean` (`Compiled.reply`), with the compiled body as the added last
argument.
-/
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1600000
set_option synthInstance.maxSize 4096

namespace QromOT.BatchOT.Grouped.Lattice.Certified
open Cslib Cslib.Quantum Cslib.Crypto Cslib.Probability
open Cslib.Crypto.Protocols.UC Cslib.Crypto.Protocols.UC.Quantum
open Turing.MultiTapeTM
open QromOT.BatchOTq QromOT.BatchOT.Grouped.Shape QromOT.BatchOT.Grouped.Shape.Encoding
open QromOT.BatchOT.Global.SimQPT (WordStage)
open QromOT.BatchOT.Global.CertifiedNetworkPorts (word)
open FS.Growing FourWay

/-- **The reply draws no coins** when its body does. -/
theorem NoSample.reply {P : Params} {S : Shape P} [LocalCodec S.codec] (s : S.Sender)
    (k : S.First) (hb : NoSample (Reads.makeBody s k s.difference.val)) :
    NoSample (Reads.reply s k) := by
  unfold Reads.reply
  refine hb.bind fun _ => (NoSample.fetch _ _ _).bind fun _ => (NoSample.fetch _ _ _).bind
    fun _ => (NoSample.fetch _ _ _).bind fun _ => (NoSample.fetch _ _ _).bind
      fun _ => (NoSample.fetch _ _ _).bind fun _ => ?_
  exact (NoSample.gather _ fun _ => NoSample.gather _ fun _ => NoSample.fetch _ _ _).bind
    fun _ => NoSample.pure _

section Programs
open FourWay.State (sender)
variable {Op : Type} [DecidableEq Op] {α : Type} {i : α ↪ List Bool} {κ : α → ℕ}
  (F : Fetcher Op i κ) (hF : F.Orders) (hκ : ComputableInPolyTime κ i encUnary)

include hκ in
/-- The code word of the sender's difference label (the `δ` argument of the compiled body). -/
theorem ReplyAux.differenceVal_ppt (s : (a : α) → (shape (κ a)).Sender)
    (hs : ComputableInPolyTime (fun a => word (sender (κ a)) (s a)) i encBits) :
    ComputableInPolyTime (fun a => word (bitsCode (label (κ a))) (s a).difference.val) i
      encBits := by
  have e : (fun a => word (bitsCode (label (κ a))) (s a).difference.val) =
      fun a => LinearWord.difference.run (word (Sample.diffCode (κ a)) (s a).difference) :=
    funext fun a => (LinearWord.difference_exact (κ a) (s a).difference).symm
  rw [e]
  exact LinearWord.difference.ppt.comp (ReplyAux.difference_ppt hκ s hs)

/-- **X1p2b: the reply, compiled** from the compiled body (X1p2a, argument `body`). -/
def Compiled.reply (s : (a : α) → (shape (κ a)).Sender)
    (hs : ComputableInPolyTime (fun a => word (sender (κ a)) (s a)) i encBits)
    (k : (a : α) → (shape (κ a)).First)
    (hk : ComputableInPolyTime (fun a => word (Wire.first (κ a)) (k a)) i encBits)
    (body : Compiled F (fun a => Wire.body (κ a))
      (fun a => Reads.makeBody (s a) (k a) (s a).difference.val)) :
    Compiled F (fun a => (Wire.response (κ a)).prod (bitsCode (label (κ a))))
      (fun a => Reads.reply (s a) (k a)) :=
  Compiled.ofEq F
    (ReplyAux.bindFull F body (fun a => Wire.full_body (κ a))
      (fun a L => ReplyAux.restFirst (κ a) (s a) (k a) L)
      (ReplyAux.stageFirst (ReplyAux.ext F) (hF.comap _ _ _)
        (hκ.comp (ComputableInPolyTime.fst i encBits)) (fun b => s b.1)
        (hs.comp (ComputableInPolyTime.fst i encBits))
        (fun b => ReplyAux.fullDec (Wire.body (κ b.1)) (Wire.full_body (κ b.1)) b.2)
        (ReplyAux.fullDec_ppt Wire.width_body Wire.full_body
          (hκ.comp (ComputableInPolyTime.fst i encBits)) (ComputableInPolyTime.snd i encBits))
        (fun b => k b.1) (hk.comp (ComputableInPolyTime.fst i encBits))))
    (fun a => (ReplyAux.reply_eq (κ a) (s a) (k a)).symm)

end Programs

end QromOT.BatchOT.Grouped.Lattice.Certified
