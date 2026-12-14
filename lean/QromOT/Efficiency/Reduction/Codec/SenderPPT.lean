import QromOT.Efficiency.Reduction.Codec.InitSender

namespace QromOT.BatchOT.Global.CertifiedFixedCodec
open Cslib Cslib.Probability Cslib.Crypto.Protocols.UC Cslib.Crypto.Protocols.UC.Quantum
open QromOT.BatchOT QromOT.BatchOTq CertifiedNetworkCodecs CertifiedNetworkPorts
open HonestQPTState (TapeFields)
open HonestQPTFrame CertifiedPartyUniform
open Turing.MultiTapeTM ComputableInPolyTime

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 3000000

variable {F : ℕ → Params} {T : ∀ k, TapeFields (F k)} {D : ∀ k, Fields (F k)}

private theorem packedRows_ppt {A : Type} {i : A ↪ List Bool} {n : A → ℕ}
    (f : A × ℕ → List Bool) (hn : ComputableInPolyTime n i encUnary)
    (hf : ComputableInPolyTime f (encProd i encUnary) encBits) :
    ComputableInPolyTime (fun a => ((List.finRange (n a)).map fun j => f (a,j.val)).flatten)
      i encBits := by
  let lt := unary_lt' (snd i encUnary) (hn.comp (fst i encUnary))
  have h : ComputableInPolyTime (fun p : A × ℕ =>
      if p.2 < n p.1 then f p else []) (encProd i encUnary) encBits := by
    simpa only [Function.comp_apply, decide_eq_true_eq] using (lt.ite hf (const []))
  exact bitsFlatten (SimQPT.indexed_words_ppt (fun a j => f (a,j.val)) hn h)

theorem senderStartWord_ppt (w : FieldWidths F D T) :
    ComputableInPolyTime (fun p : SizedWord => senderStartWord (F p.1) (T p.1) (D p.1) p.2)
      encSizedWord encBits := by
  let n : SizedWord → ℕ := fun p => Fintype.card (F p.1).Row
  let i₁ := (fst encUnary encBits)
  let hword := snd encUnary encBits
  let hn : ComputableInPolyTime n encSizedWord encUnary := w.rows.comp i₁
  let kc := unary_mul' hn (w.keygen.comp i₁)
  let off := unary_add' hn kc
  have wn : HasWidth (fun k => SimQPT.nonce (F k)) := by
    let p := SimQPT.width_both w.pad
    exact SimQPT.width_rows (width_prod w.key (width_prod p p)) w.rows
  let hw := wn.comp i₁
  let b := bitsTake.comp (hword.prod hn)
  let ky := slice_lift hword hn kc
  let nn := slice_lift hword off hw
  let rest := bitsDropWithInput hword (unary_add' off hw)
  let blank := (bitsReplicate false).comp ((senderBlankWidth_ppt w).comp i₁)
  let lift := fst encSizedWord encUnary
  let index := snd encSizedWord encUnary
  let branch := decide_eq' (slice_lift (b.comp lift) index (const 1)) (const [true])
  let k := w.key.comp (i₁.comp lift)
  let q := w.pad.comp (i₁.comp lift)
  let q2 := unary_mul' (const 2) q
  let stride := unary_add' k (unary_add' q2 q2)
  let row := slice_lift (nn.comp lift) (unary_mul' index stride) stride
  let f1 := bitsTake.comp (row.prod (unary_add' k q2))
  let fstPads := slice_lift row (unary_add' k (const 0)) q2
  let sndPads := slice_lift row (unary_add' k q2) q2
  let start := branch.ite q (const 0)
  let d := slice_lift fstPads start q
  let z := slice_lift sndPads start q
  let pz := packedRows_ppt _ hn z
  let pd := packedRows_ppt _ hn d
  let pf := packedRows_ppt _ hn f1
  exact bitsAppend (bitsAppend hword
    (bitsAppend b (bitsAppend ky (bitsAppend pz (bitsAppend pd rest)))))
    (bitsAppend pf blank)

noncomputable def senderInitializer (w : FieldWidths F D T)
    {μ : ∀ k, PMF (FS.KeyMemory.Coins (F k))}
    (s : EncodedSampler (fun k => senderCoins (F k) (T k) (D k)) μ) :
    EncodedSampler (fun k => senderPrefix (F k) (T k) (D k)) (fun k => (μ k).map senderStart) where
  draw k := senderStart <$> s.draw k
  error := s.error
  close k := by simpa only [ProbComp.eval_map] using (s.close k).map senderStart
  ppt := by
    refine (s.ppt.map_with (f := fun k x => senderStartWord (F k) (T k) (D k) x) (senderStartWord_ppt w)).congr fun k => ?_
    rw [Functor.map_map, Functor.map_map, ProbComp.eval_map, ProbComp.eval_map]
    exact congrArg (fun f => (s.draw k).eval.map f)
      (funext fun d => senderStartWord_eq (T k) (D k) d)

end QromOT.BatchOT.Global.CertifiedFixedCodec
