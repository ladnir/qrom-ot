module

public import EchoOT.InteractiveSender
public import EchoOT.SenderLWE
import all EchoOT.InteractiveSender
import all EchoOT.NativeSenderIdealCursor
import all EchoOT.PackedInstance

/-! The two labelled simulation tapes are native independent draws.
Refreshing just their addresses preserves this exact product law. -/

public section

namespace EchoOT.InteractiveSender

open Cslib Cslib.Probability PackedInstance
open ProofInterface (average)
open scoped Classical BigOperators
attribute [local instance] Parameters.prime InteractiveSender.receiverFinite

/-- The finite average over a labelled product equals two independent draws
in false/true label order. -/
theorem average_labelled {X : Type} [Fintype X] (d : PMF X) (f : Real.Branches X → ℝ) :
    average (PMF.pi (fun _ : Bool => d)) f =
      average d fun x => average d fun y => f (SenderLWE.label false x y) := by
  let pair : Real.Branches X ≃ X × X :=
    ⟨fun t => (t false,t true), fun t => SenderLWE.label false t.1 t.2,
      fun t => by funext b; cases b <;> rfl, fun _ => rfl⟩
  unfold average
  calc
    _ = ∑ xy : X × X, (d xy.1).toReal * (d xy.2).toReal * f (pair.symm xy) := by
      apply Fintype.sum_equiv pair
      intro t
      rw [pair.symm_apply_apply]
      change (PMF.pi (fun _ : Bool => d) t).toReal * f t =
        (d (t false)).toReal * (d (t true)).toReal * f t
      rw [PMF.pi_apply, Fintype.prod_bool, ENNReal.toReal_mul, mul_comm (d (t true)).toReal (d (t false)).toReal]
    _ = _ := by
      simp only [Fintype.sum_prod_type, Finset.mul_sum, ← mul_assoc]
      rfl

variable (p : Parameters) {Q V Proof PC SC : ℕ → Type}
  [∀ j, DecidableEq (Q j)] [∀ j, Fintype (V j)] [∀ j, Nonempty (V j)]
  (B : Backend p Q V Proof PC SC) (i : ℕ) (pub : p.Matrix i)

omit [∀ j, Fintype (V j)] [∀ j, Nonempty (V j)] in
/-- Projecting the two tapes to LWE seeds preserves both labels and their
independence, including the association of each secret and its error. -/
theorem labelledSeeds_law :
    (draw p B i pub).map (NativeSenderIdealReplay.labelledSeeds p B i pub) =
      PMF.pi (fun _ : Bool => SenderLWE.seedLaw (fieldNoise p B i)) := by
  unfold draw NativeSenderIdealReplay.labelledSeeds
  rw [← PMF.pi_map]
  simp only [receiverSeed_law]

@[expose] def refreshAddress (t : Real.ReceiverTape (primitives p B i pub)) (k : p.Keys i) :
    Real.ReceiverTape (primitives p B i pub) :=
  {t with opposite := k}

@[expose] def refreshAddresses (t : Tape p B i pub) (k : Real.Branches (p.Keys i)) :
    Tape p B i pub :=
  fun b => refreshAddress p B i pub (t b) (k b)

omit [∀ j, Fintype (V j)] [∀ j, Nonempty (V j)] in
theorem refreshAddress_law :
    ((receiverTape p B i pub).eval.bind fun t =>
      (PMF.uniformOfFintype (p.Keys i)).map (refreshAddress p B i pub t)) =
    (receiverTape p B i pub).eval := by
  unfold receiverTape
  simp only [ProbComp.eval_bind, ProbComp.eval_uniform, ProbComp.eval_pure,
    _root_.PMF.bind_bind, _root_.PMF.pure_bind]
  congr 1
  funext s
  congr 1
  funext e
  unfold _root_.PMF.map
  simp [Function.comp_def, refreshAddress, _root_.PMF.bind_const]

omit [∀ j, Fintype (V j)] [∀ j, Nonempty (V j)] in
/-- Replace both addresses by independent uniform addresses after the
complete private tape draw, without changing the joint law. -/
theorem refreshAddresses_law :
    ((draw p B i pub).bind fun t =>
      (PMF.uniformOfFintype (Real.Branches (p.Keys i))).map (refreshAddresses p B i pub t)) =
    draw p B i pub := by
  unfold draw refreshAddresses
  rw [← (PMF.pi_uniformOfFintype (ι := Bool) (α := fun _ => p.Keys i))]
  have mapEach (t : Tape p B i pub) :
      (PMF.pi fun _ : Bool => PMF.uniformOfFintype (p.Keys i)).map
        (fun k b => refreshAddress p B i pub (t b) (k b)) =
      PMF.pi (fun b => (PMF.uniformOfFintype (p.Keys i)).map (refreshAddress p B i pub (t b))) :=
    (PMF.pi_map (ι := Bool) (fun _ => PMF.uniformOfFintype (p.Keys i))
      (fun b => refreshAddress p B i pub (t b))).symm
  simp_rw [mapEach]
  exact (PMF.pi_bind (ι := Bool) (fun _ => (receiverTape p B i pub).eval)
    (fun _ t => (PMF.uniformOfFintype (p.Keys i)).map (refreshAddress p B i pub t))).symm.trans
    (congrArg PMF.pi (funext fun _ => refreshAddress_law p B i pub))

omit [∀ j, Fintype (V j)] [∀ j, Nonempty (V j)] in
theorem labelledTape_refresh (t : Tape p B i pub) (k : Real.Branches (p.Keys i)) :
    NativeSenderIdealReplay.labelledTape p B i pub (refreshAddresses p B i pub t k) =
      {NativeSenderIdealReplay.labelledTape p B i pub t with addresses := k} := by
  unfold NativeSenderIdealReplay.labelledTape refreshAddresses refreshAddress
  rfl

omit [∀ j, Fintype (V j)] [∀ j, Nonempty (V j)] in
theorem refresh_average (f : Tape p B i pub → ℝ) :
    average (draw p B i pub) f = average (draw p B i pub) fun t =>
      𝔼 xy : p.Keys i × p.Keys i, f (refreshAddresses p B i pub t (SenderLWE.label false xy.1 xy.2)) := by
  conv_lhs => rw [← refreshAddresses_law]
  simp only [AdaptiveProof.average_bind, AdaptiveProof.average_map]
  apply congrArg (average (draw p B i pub))
  funext t
  rw [← (PMF.pi_uniformOfFintype (ι := Bool) (α := fun _ => p.Keys i)), average_labelled]
  simp only [AdaptiveProof.average_uniform, ← Finset.univ_product_univ, Finset.expect_product]

omit [∀ j, Fintype (V j)] [∀ j, Nonempty (V j)] in
theorem seed_average (f : Real.Branches (SenderLWE.Seed (p.q i) (p.rows i) (p.dim i)) → ℝ) :
    average (draw p B i pub) (fun t => f (NativeSenderIdealReplay.labelledSeeds p B i pub t)) =
      average (SenderLWE.seedLaw (fieldNoise p B i)) fun x =>
        average (SenderLWE.seedLaw (fieldNoise p B i)) fun y => f (SenderLWE.label false x y) := by
  rw [← AdaptiveProof.average_map, labelledSeeds_law, average_labelled]

end EchoOT.InteractiveSender
