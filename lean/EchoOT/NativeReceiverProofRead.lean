module

public import EchoOT.ReceiverAdaptive
import all EchoOT.ReceiverAdaptive
import all EchoOT.ReceiverSwitch
import all EchoOT.AdaptiveProof
import all EchoOT.ProofInterface

/-! The genuine prover is read-only. The common challenge replay resumes from
the original oracle with the exact ciphertexts and proof bytes it supplied. -/
public section
namespace EchoOT.ReceiverSwitch

open Finset
open ReceiverPrefix (Setup Key)
open ProofInterface (average)
open Cslib.Probability.PMF
open scoped BigOperators Classical

variable {q N n m ℓ g width : ℕ} [Fact q.Prime]
variable {Q V Z E L T U M Proof PC SC : Type}
variable [Fintype Q] [Fintype Z] [Fintype E] [Fintype L] [Fintype T]


variable [Fintype M] [Fintype U]
variable (pre : ProofInterface.Prefix (Key q N) Q V Z M width)
  (first : M → ReceiverPrefix.FirstFlight q N)
  (replay : M → EchoReplay q N n m ℓ g width Q Z E L T Proof)
  (noSecond : ProofInterface.Continuation (Key q N) Q Z M U (Statement q N n m g) Proof width)
  (A : Setup q N n) (D : ZMod q)

variable [DecidableEq Q]
variable (S : ProofInterface.Scheme Q V (Statement q N n m g) (PackedWitness N m g) Proof PC SC)
  (H : ProofInterface.Tables (Key q N) Q V)

theorem genuine_history (w : PackedWitness N m g) (tape : PC) (h : M) :
    AdaptiveProof.onHistory (adaptiveTest pre first replay noSecond A D w)
      (fun stmt wit => S.prove stmt wit tape) H h =
      let skip := noSecond.accept (H.encode pre.mr pre.proof) h none (pre.branch H h)
      match first h with
      | none => skip
      | some t =>
        if t false = t true then skip else
          let keys := ReceiverPrefix.reconstructedKeys H.1 t
          let ct := fun b => PackedRegev.encrypt A D (keys b) g w.1 (w.2 b)
          let π := ((S.prove (t,keys,ct) w tape).run H.2).1
          ((replay h).commonTail A D keys (ct,π) w.1).score (H.encode pre.mr pre.proof) (pre.branch H h) := by
  simp only [AdaptiveProof.onHistory,adaptiveTest,commonRequest_run,ProofInterface.Experiment.issue_readOnly]
  cases first h with
  | none => rfl
  | some t =>
    by_cases tie : t false = t true
    · simp only [Option.bind,tie,↓reduceIte]; rfl
    · simp only [Option.bind,tie,↓reduceIte,ProofInterface.Experiment.issue,honestProofRequest]
      rfl

end EchoOT.ReceiverSwitch
