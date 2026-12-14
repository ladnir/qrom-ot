import QromOT.Efficiency.Reduction.Codec.WarmRecvExact
import QromOT.Efficiency.Reduction.Codec.WarmRecvPPT

namespace QromOT.BatchOT.Global.CertifiedFixedCodec
open Cslib Cslib.Probability Cslib.Crypto.Protocols.UC Cslib.Crypto.Protocols.UC.Quantum
open QromOT.BatchOTq QromOT.BatchOTq.Compact.PassiveReduction
open CertifiedNetworkCodecs CertifiedNetworkPorts CertifiedPartyUniform
open HonestQPTField (Algebra)
open HonestQPTFrame
open Turing.MultiTapeTM

variable {F : ℕ → Params} {D : ∀ k, Fields (F k)} {T : ∀ k, HonestQPTState.TapeFields (F k)}

/-- Polynomial time on encoded warm states, including states with empty sampling slots. -/
theorem warmNet_ppt {X : Type} {enc : X ↪ Word} {k : X → ℕ}
    (A : Algebra F D) (w : FieldWidths F D T)
    (s : ∀ x, Warm (F (k x))) (i : X → Fin 2)
    (hk : ComputableInPolyTime k enc encUnary)
    (hs : ComputableInPolyTime (fun x => word (honestWarm (F (k x)) (D (k x))) (s x)) enc encBits)
    (hb : ComputableInPolyTime (fun x => decide (i x = (0 : Fin 2))) enc encBool)
    (hp : IsPPTOn encUnary encBits
      (fun k => word (pairs (F k) (D k)) <$> ProbComp.uniform (F k).Pairs))
    (hc : IsPPTOn encUnary encBits
      (fun k => word (choice (F k)) <$> ProbComp.uniform (F k).Choice)) :
    IsPPTOn enc (encProd encBits encBits)
      (fun x => warmResultWord (D (k x)) <$> warmNet (.deliver (i x)) (s x)) := by
  refine (warmDeliverWord_lift A w hk hs hb (hp.preprocess hk) (hc.preprocess hk)).congr fun x => ?_
  rw [warmDeliverWord_exact]

end QromOT.BatchOT.Global.CertifiedFixedCodec
