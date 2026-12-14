import QromOT.Efficiency.Execution.GlobalCompEq
import CslibFrontier.Crypto.Protocols.UC.Quantum.QPT.DependentForward
import CslibFrontier.Tactic.RealizePPT

/-! # Forwarding the authenticated setup in an open QPT controller -/

noncomputable section
set_option backward.isDefEq.respectTransparency false
namespace QromOT.BatchOT.Global.CertifiedGlobalCompPass

open Cslib Cslib.Quantum Cslib.Crypto.Protocols.UC Cslib.Crypto.Protocols.UC.Quantum
open Cslib.Probability Turing.MultiTapeTM ComputableInPolyTime
open CertifiedGlobalCompEq DepWordInterface
open scoped Cslib.OracleSpec

variable {n : ℕ} {O N K R E : ℕ → Type} {G : ℕ → Type}
  {LG GS : ∀ k, G k → Type} {LK : ∀ k, K k → Type} {LE : ∀ k, N k → Type}
  {S : (k : ℕ) → Finset (Fin n) →
    QMachine (O k) (Sum.elim (LK k) (LG k)) (netSpec (K k) (R k) ⊕ₒ GS k) (LE k) (netSpec (N k) (E k))}
  {iK : DepWordInterface (fun k => netSpec (K k) (R k))} {iG : DepWordInterface GS}
  {iE : DepWordInterface (fun k => netSpec (N k) (E k))}
  {cK : ∀ k, K k → ℕ} {cG : ∀ k, G k → ℕ} {cE : ∀ k, N k → ℕ}
  {lK : ∀ k q, LK k q ≃ Fin (cK k q)} {lG : ∀ k q, LG k q ≃ Fin (cG k q)}
  {lE : ∀ k q, LE k q ≃ Fin (cE k q)}

private abbrev Input (n : ℕ) (Ch : Type) := PPTParam n × (Ch × List Bool) × List Bool
private abbrev inEnc (n : ℕ) (Ch : Type) [Finite Ch] :=
  encHandlerCall (encPPTParam n) (encFinite Ch) encBits

private def forwardWord (b : DepQPTCertificate S (iK.sum iG) iE (lendSum lK lG) lE)
    (ch : iG.Channel) (p : PPTParam n) (word st : List Bool) :
    FunctionOracleComp (DeviceOperation ⊕ (iK.sum iG).Channel) (List Bool × List Bool) :=
  let q := iG.decodeQuery p.secParam ch word
  let codec := b.codec p.secParam p.corrupted
  (fun r => (iG.reply p.secParam q (iG.decodeReply p.secParam q r), codec.enc (codec.decode st))) <$>
    (List.take p.replyBound <$>
      ProbOracleComp.query (.inr (.inr ch), (encProd encBits (encList encUnary))
        (iG.requestNormalize p.secParam ch word, List.range (cG p.secParam q))))

private theorem forwardWord_eq (b : DepQPTCertificate S (iK.sum iG) iE (lendSum lK lG) lE)
    (ch : iG.Channel) (p : PPTParam n) (word st : List Bool) :
    qWordHandleDep (fun k C => pass (S k C)) (iK.sum iG) (iE.sum iG) (lendSum lK lG)
      (lendSum lE lG) b.own b.codec p (.inr ch, word) st =
    forwardWord b ch p word st := by
  let q := iG.decodeQuery p.secParam ch word
  have hq := (iG.atParam p.secParam).request_decodeQuery ch word
  change iG.channel p.secParam q = ch ∧ iG.request p.secParam q = iG.requestNormalize p.secParam ch word at hq
  unfold qWordHandleDep qWordHandle forwardWord
  change _ <$> qLowerWith ((iK.sum iG).atParam p.secParam) (lendSum lK lG p.secParam)
    (WirePos.frame (b.own p.secParam) (cG p.secParam q) (lG p.secParam q)) p.replyBound
    (((pass (S p.secParam p.corrupted)).handle (.inr q)).run _) = _
  rw [pass_inr, qLowerWith_map, qLowerWith_query_inr]
  have hp : lentPositions (WirePos.frame (b.own p.secParam) (cG p.secParam q)
      (lG p.secParam q)) (lG p.secParam q) Function.Embedding.inr = List.range (cG p.secParam q) := by
    apply List.ext_getElem <;> simp [lentPositions]
  simp only [DepWordInterface.atParam, DepWordInterface.sum, WordInterface.sum,
    DepWordInterface.lendSum, hp, Sum.map_inr, Sum.elim_inr, hq.1, hq.2, Functor.map_map]
  rfl

private theorem ownWord_eq (b : DepQPTCertificate S (iK.sum iG) iE (lendSum lK lG) lE)
    (ch : iE.Channel) (p : PPTParam n) (word st : List Bool) :
    qWordHandleDep (fun k C => pass (S k C)) (iK.sum iG) (iE.sum iG) (lendSum lK lG)
      (lendSum lE lG) b.own b.codec p (.inl ch, word) st =
    qWordHandleDep S (iK.sum iG) iE (lendSum lK lG) lE b.own b.codec p (ch,word) st := rfl

private abbrev LendingCost :=
  ComputableInPolyTime
    (fun x : PPTParam n × (iG.Channel × List Bool) =>
      cG x.1.secParam (iG.decodeQuery x.1.secParam x.2.1 x.2.2))
    (encProd (encPPTParam n) (encProd (encFinite iG.Channel) encBits)) encUnary

private theorem forwardWord_ppt (b : DepQPTCertificate S (iK.sum iG) iE (lendSum lK lG) lE)
    (hn : iG.UniformNormalization) (hcard : LendingCost (n := n) (iG := iG) (cG := cG))
    (ch : iG.Channel) :
    IsOraclePPTOn (inEnc n (iE.sum iG).Channel) (encProd encBits encBits)
      (fun x : Input n (iE.sum iG).Channel => forwardWord b ch x.1 x.2.1.2 x.2.2) := by
  let I := inEnc n (iE.sum iG).Channel
  let X := Input n (iE.sum iG).Channel
  let pack (x : List Bool × List ℕ) := (encProd encBits (encList encUnary)) x
  have hpack : ComputableInPolyTime pack (encProd encBits (encList encUnary)) encBits :=
    .of_eq fun _ => rfl
  have hlen := hcard.comp (by unfold I X Input inEnc encHandlerCall; fun_prop :
    ComputableInPolyTime (fun x : X => (x.1, ch, x.2.1.2)) I _)
  have hnorm := hn.request.comp
    (by unfold I X Input inEnc encHandlerCall DepWordInterface.normInput; realize_ppt :
      ComputableInPolyTime (fun x : X => (x.1.secParam, ch, x.2.1.2)) I _)
  have hlimit : ComputableInPolyTime (fun x : X => x.1.replyBound) I encUnary := by
    unfold I X Input inEnc encHandlerCall
    fun_prop
  have hq := IsOraclePPTOn.query_take (Operation := DeviceOperation ⊕ (iK.sum iG).Channel)
    (.inr (.inr ch)) (hpack.comp (hnorm.prod (ComputableInPolyTime.range.comp hlen))) hlimit
  have hreply := hn.reply.comp (g := fun x : X × List Bool => (x.1.1.secParam, ch, x.2))
    (show ComputableInPolyTime _ (encProd I encBits) _ from by
      unfold I X Input inEnc encHandlerCall DepWordInterface.normInput
      realize_ppt)
  have hstate := b.normalize.comp
    (by unfold I X Input inEnc encHandlerCall; fun_prop :
      ComputableInPolyTime (fun x : X × List Bool => (x.1.1, x.1.2.2)) (encProd I encBits) _)
  refine (hq.map_with (f := fun (x : X) r =>
    (iG.replyNormalize x.1.secParam ch r,
      (b.codec x.1.secParam x.1.corrupted).enc ((b.codec x.1.secParam x.1.corrupted).decode x.2.2)))
    (hreply.prod hstate)).of_eq fun x => ?_
  simp only [forwardWord, Function.comp_apply, pack, iG.reply_decodeReply,
    (iG.request_decodeQuery x.1.secParam ch x.2.1.2).1]

/-- The controller's ordinary port is unchanged. The extra branch forwards
the whole normalized setup request and its lent wires. Its work is therefore
polynomial in the input word length, even for arbitrary-length writes. -/
def certificate (b : DepQPTCertificate S (iK.sum iG) iE (lendSum lK lG) lE)
    (hn : iG.UniformNormalization) (hcard : LendingCost (n := n) (iG := iG) (cG := cG)) :
    DepQPTCertificate (fun k C => pass (S k C)) (iK.sum iG) (iE.sum iG)
      (lendSum lK lG) (lendSum lE lG) where
  codec := b.codec
  own := b.own
  init := b.init
  normalize := b.normalize
  lendCard := by
    refine finite_cases (tag := fun x : PPTParam n × ((iE.sum iG).Channel × List Bool) => x.2.1)
      (tagEncoding := encFinite (iE.sum iG).Channel)
      (branch := fun ch x => Sum.elim (cE x.1.secParam) (cG x.1.secParam)
        ((iE.sum iG).decodeQuery x.1.secParam ch x.2.2)) (by fun_prop) ?_
    rintro (ch | ch)
    · exact b.lendCard.comp (g := fun x : PPTParam n × ((iE.sum iG).Channel × List Bool) =>
        (x.1, ch, x.2.2)) (by fun_prop)
    · exact hcard.comp (g := fun x : PPTParam n × ((iE.sum iG).Channel × List Bool) =>
        (x.1, ch, x.2.2)) (by fun_prop)
  growth := b.growth
  growth_poly := b.growth_poly
  handle := by
    refine IsOraclePPTOn.finite_cases (tag := fun x : Input n (iE.sum iG).Channel => x.2.1.1)
      (tagEncoding := encFinite (iE.sum iG).Channel)
      (branch := fun ch (x : Input n (iE.sum iG).Channel) =>
        qWordHandleDep (fun k C => pass (S k C)) (iK.sum iG) (iE.sum iG) (lendSum lK lG)
          (lendSum lE lG) b.own b.codec x.1 (ch, x.2.1.2) x.2.2)
      (input := inEnc n (iE.sum iG).Channel) (by unfold inEnc encHandlerCall Input; fun_prop) ?_
    rintro (ch | ch)
    · exact (b.handle.preprocess (by unfold encHandlerCall Input; fun_prop :
        ComputableInPolyTime (fun x : Input n (iE.sum iG).Channel =>
          (x.1, (ch, x.2.1.2), x.2.2)) _ _)).of_eq fun x => (ownWord_eq b ch x.1 x.2.1.2 x.2.2).symm
    · exact (forwardWord_ppt b hn hcard ch).of_eq fun x => (forwardWord_eq b ch x.1 x.2.1.2 x.2.2).symm
  preserve := by
    rintro p ⟨ch | ch, word⟩ s out hout
    · rw [ownWord_eq] at hout
      exact b.preserve p (ch,word) s out hout
    · change (S p.secParam p.corrupted).State at s
      rw [forwardWord_eq, forwardWord, OracleComp.mem_supportWith_map_iff] at hout
      obtain ⟨_, _, rfl⟩ := hout
      let c := b.codec p.secParam p.corrupted
      exact (congrArg (fun z => (c.enc z).length) (c.decode_enc s)).trans_le (Nat.le_add_right _ _)
  elementary k C q s := by
    rcases q with q | q
    · exact b.elementary k C q s
    · rw [pass_inr, OracleComp.queriesSatisfy_map_iff]
      exact OracleComp.QueriesSatisfy.query trivial

end QromOT.BatchOT.Global.CertifiedGlobalCompPass
