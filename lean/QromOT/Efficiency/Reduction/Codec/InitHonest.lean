import QromOT.Efficiency.Reduction.Codec.Defaults

/-! # Initialize the actual fixed honest controller from its encoded cold draw -/

namespace QromOT.BatchOT.Global.CertifiedFixedCodec
open Cslib Cslib.Probability Cslib.Crypto.Protocols.UC Cslib.Crypto.Protocols.UC.Quantum
open QromOT.BatchOT QromOT.BatchOTq Receiver.Rows CertifiedNetworkCodecs CertifiedNetworkPorts
open HonestQPTState (TapeFields)
open CertifiedPartyUniform
open Turing.MultiTapeTM ComputableInPolyTime

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2500000

variable {F : ℕ → Params} {T : ∀ k, TapeFields (F k)} {D : ∀ k, Fields (F k)}
  {H : ∀ k, RowHiding (F k)} {tail : ∀ k, BitCode (H k).Tail}
  {matrix : ∀ k, BitCode (F k).RowPub}

def honestPadding (F : ℕ → Params) (T : ∀ k, TapeFields (F k)) (D : ∀ k, Fields (F k))
    {H : ∀ k, RowHiding (F k)} (tail : ∀ k, BitCode (H k).Tail)
    (matrix : ∀ k, BitCode (F k).RowPub) (k : ℕ) : ℕ :=
  let cold := (honestCoins (F k) (T k) (D k) (tail k)).width
  max cold ((honestWrites (F k) (matrix k)).width + (honestWarm (F k) (D k)).width) - cold +
    (passiveFront (F k) (D k)).width

theorem word_honestStart (k : ℕ) (d : Compact.PassiveReduction.Coins (H k)) :
    word (honestPrefix (F k) (T k) (D k) (tail k) (matrix k)) (honestStart d) =
    [false] ++ word (honestCoins (F k) (T k) (D k) (tail k)) d ++
      List.replicate (honestPadding F T D tail matrix k) false := by
  unfold honestPrefix honestStart honestInner honestPadding
  rw [word_prod, word_sum_inl]
  have hf : word (passiveFront (F k) (D k)) none =
      List.replicate (passiveFront (F k) (D k)).width false :=
    word_option_none _
  rw [hf, List.append_assoc _ (List.replicate _ _) _, ← List.replicate_add]
  rfl

theorem honestPadding_ppt (w : HonestQPTFrame.FieldWidths F D T)
    (v : HonestQPTFrame.FieldValidity F D T) (ht : UniformCode tail) (hm : UniformCode matrix) :
    ComputableInPolyTime (honestPadding F T D tail matrix) encUnary encUnary :=
  let cold := (uniform_honestCoins w v ht).width
  let warm := ((uniform_honestWrites w v hm).prod (uniform_honestWarm w v)).width
  unary_add' (unary_sub.comp ((unary_max.comp (cold.prod warm)).prod cold))
    (uniform_passiveFront w v).width

/-- The initializer is one cold draw followed by fixed-width zero padding.
It incurs precisely the statistical charge of that cold draw. -/
noncomputable def honestInitializer (w : HonestQPTFrame.FieldWidths F D T)
    (v : HonestQPTFrame.FieldValidity F D T) (ht : UniformCode tail) (hm : UniformCode matrix)
    {μ : ∀ k, PMF (Compact.PassiveReduction.Coins (H k))}
    (d : EncodedSampler (fun k => honestCoins (F k) (T k) (D k) (tail k)) μ) :
    EncodedSampler (fun k => honestPrefix (F k) (T k) (D k) (tail k) (matrix k))
      (fun k => (μ k).map honestStart) where
  draw k := honestStart <$> d.draw k
  error := d.error
  close k := by simpa only [ProbComp.eval_map] using (d.close k).map honestStart
  ppt := by
    let p := (bitsReplicate false).comp (honestPadding_ppt w v ht hm)
    refine (d.ppt.map_with (f := fun k x => [false] ++ x ++
      List.replicate (honestPadding F T D tail matrix k) false)
      (bitsAppend (bitsAppend (const [false]) (snd _ _)) (p.comp (fst _ _)))).congr fun k => ?_
    rw [Functor.map_map, Functor.map_map, ProbComp.eval_map, ProbComp.eval_map]
    exact congrArg (fun f => (d.draw k).eval.map f)
      (funext fun u => (word_honestStart (matrix := matrix) k u).symm)

end QromOT.BatchOT.Global.CertifiedFixedCodec
