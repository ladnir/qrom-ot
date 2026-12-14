import EchoOT.BatchOT.Global.M6FixedCodecWarmRecvExact
import EchoOT.BatchOT.Global.M6FixedCodecWarmRecvPPT

namespace EchoOT.BatchOT.Global.M6FixedCodec
open Cslib Cslib.Probability Cslib.Crypto.Protocols.UC Cslib.Crypto.Protocols.UC.Quantum
open EchoOT.BatchOTq EchoOT.BatchOTq.Compact.PassiveReduction
open M6NetworkCodecs M6NetworkPorts M6PartyUniform
open M6HonestQPTField (Algebra)
open M6HonestQPTFrame
open Turing.MultiTapeTM

variable {F : ℕ → Params} {D : ∀ k, Fields (F k)} {T : ∀ k, M6HonestQPTState.TapeFields (F k)}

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

end EchoOT.BatchOT.Global.M6FixedCodec
