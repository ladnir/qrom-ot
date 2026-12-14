import QromOT.Efficiency.Execution.OneRead
import CslibFrontier.Crypto.Protocols.UC.Quantum.QPT.Classical

/-! # Strict PPT and advice preservation of the one-read prefix -/

noncomputable section
namespace QromOT.BatchOT.Global.CertifiedPrefix
open Cslib Cslib.Crypto Cslib.Quantum Cslib.Probability
open Cslib.Crypto.Protocols.UC Cslib.Crypto.Protocols.UC.Quantum
open FullParallel Turing.MultiTapeTM ComputableInPolyTime

variable {I : Type} {Y : ℕ → Type} (q : I)
  (port : DepWordInterface (fun k (_ : I) => Y k))
  (lend : ∀ (_ : ℕ) (_ : I), Empty ≃ Fin 0)

def augment (e : EnvParam) (x : List Bool) : EnvParam :=
  {e with aux := pack x e.aux}

private theorem channel [Subsingleton I] (k : ℕ) (c : port.Channel) :
    port.channel k q = c := by
  exact (congrArg (port.channel k) (Subsingleton.elim q (port.decodeQuery k c []))).trans
    (port.request_decodeQuery k c []).1

private theorem request [Subsingleton I] (hn : port.UniformNormalization) :
    ComputableInPolyTime (fun e : EnvParam =>
      encProd encBits (encList encUnary) (port.request e.secParam q, []))
      encEnvParam encBits := by
  let c := port.channel 0 q
  have h := hn.request.comp (g := fun e : EnvParam => (e.secParam,c,[]))
    (by unfold DepWordInterface.normInput; realize_ppt)
  have ht : ComputableInPolyTime (fun e : EnvParam => port.request e.secParam q)
      encEnvParam encBits := by
    apply h.of_enc_eq
    intro e
    dsimp only [Function.comp_apply]
    rw [← (port.request_decodeQuery e.secParam c []).2,
      Subsingleton.elim (port.decodeQuery e.secParam c []) q]
  exact (ht.prod (const (encOut := encList encUnary) [])).of_enc_eq fun _ => rfl

private theorem augment_ppt [Subsingleton I] (hn : port.UniformNormalization) :
    ComputableInPolyTime (fun x : EnvParam × List Bool =>
      augment x.1 (port.reply x.1.secParam q (port.decodeReply x.1.secParam q x.2)))
      (encProd encEnvParam encBits) encEnvParam := by
  let c := port.channel 0 q
  have h := hn.reply.comp (g := fun x : EnvParam × List Bool => (x.1.secParam,c,x.2))
    (show ComputableInPolyTime _ (encProd encEnvParam encBits) _ from by
      unfold DepWordInterface.normInput; realize_ppt)
  have hp : ComputableInPolyTime (fun x : EnvParam × List Bool =>
      pack (port.replyNormalize x.1.secParam c x.2) x.1.aux)
      (encProd encEnvParam encBits) encBits :=
    (h.prod (by fun_prop : ComputableInPolyTime (fun x : EnvParam × List Bool => x.1.aux)
      (encProd encEnvParam encBits) encBits)).of_enc_eq fun _ => rfl
  simp only [augment,port.reply_decodeReply,channel q port _ c]
  realize_ppt

theorem reader_qpt [Subsingleton I] (hn : port.UniformNormalization)
    {Z : Body} {advice : QuantumAdvice}
    (hz : Z.IsQPTWithAdvice closedWords emptyLend advice) :
    (DepQEnvironmentOn.diagonal (reader q port Z)).IsQPTWithAdvice
      (cardS := fun _ _ => 0) port lend advice := by
  obtain ⟨own, hp, he, ha⟩ := hz
  refine ⟨own, ?_,fun k z => attach_elementary q _ (fun _ => he k _),
    fun k z => ha k (pack [] z)⟩
  let c := port.channel 0 q
  have hq := IsOraclePPTOn.query_take (Operation := DeviceOperation ⊕ port.Channel)
    (.inr c) (request q port hn) (show ComputableInPolyTime EnvParam.replyBound
      encEnvParam encUnary from by fun_prop)
  have hs := (renameQuery_ppt hp (addChannels (Ch := port.Channel))).preprocess
    (augment_ppt q port hn)
  refine (hq.keep_input.bind hs).of_eq fun e => ?_
  change _ = qLowerWith (port.atParam e.secParam) (lend e.secParam) (own e.secParam) e.replyBound
    (attach q (fun y => Z e.secParam (pack (port.reply e.secParam q y) e.aux)))
  rw [attach,qLowerWith_bind,qLowerWith_query_inr,lentPositions_of_isEmpty]
  simp only [qLowerWith_deviceAt,bind_map_left,DepWordInterface.atParam, channel q port e.secParam c]
  rfl

end QromOT.BatchOT.Global.CertifiedPrefix
