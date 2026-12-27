import QromOT.Grouped.EightDecoderLaw

/-! # From the global execution to one group’s decoder error -/
noncomputable section
namespace QromOT.BatchOT.Grouped.Eight.Suite.Encoding.Decoding
open Cslib Cslib.Probability.PMF Finset Protocol QromOT.BatchOTq
open QromOT.BatchOT.Grouped.Eight.Ring
open scoped Classical BigOperators
local notation "𝒰" => Cslib.Probability.PMF.uniformOfFintype
set_option synthInstance.maxSize 3000
set_option maxHeartbeats 1500000

variable {S : Suite} {Sid : Type} [Fintype Sid] [DecidableEq Sid]
    (E : S.Encoding Sid) (sid : Sid) (enc : ProbComp Coins) (key : ProbComp S.SK)


abbrev Input (S : Suite) := S.SK × Digit × Coins × Ring.Matrix × (R × R) × FieldVector

def proj (i : S.G) (w : Honest.Draw S Sid) : Input S :=
  let T := table (localTable sid w.2)
  let a := w.1.r.choice i
  (w.1.r.secret i,a,w.1.s.coins i,T.matrix i,T.offset,T.shifts w.1.s.ξ a)

def law (p : PMF Coins) (q : PMF S.SK) : PMF (Input S) :=
  q.bind fun t => (𝒰 Digit).bind fun a => p.bind fun c => (𝒰 Ring.Matrix).bind fun A =>
    (𝒰 (R × R)).bind fun o => (𝒰 FieldVector).map fun d => (t,a,c,A,o,d)

theorem marginal [Fintype S.SK] (i : S.G) :
    (Honest.tapes E enc key).map (proj sid i) = law (S := S) enc.eval key.eval := by
  rw [Honest.tapes,PMF.map_bind,setup_law sid E]
  simp only [PMF.map_comp,Function.comp_def,proj,local_fresh,PMF.bind_const]
  simp only [PMF.map]
  rw [PMF.bind_comm]
  let f := fun (t : S.SK) a (n : Nonce) (c : Coins) => (𝒰 S.Book).bind fun T =>
    PMF.pure (t,a,c,(table T).matrix i,(table T).offset,(table T).shifts n a)
  refine (component enc key i f).trans ?_
  unfold law
  refine congrArg _ (funext fun t => congrArg _ (funext fun a => ?_))
  have h (n : Nonce) (c : Coins) := triple i n a (fun A o d => PMF.pure (t,a,c,A,o,d))
  simp only [f,h,PMF.bind_const]
  rfl

def fails (S : Suite) (p : Input S) : Prop :=
  let (t,a,c,A,o,d) := p
  let H := head A o (triples c.1) c.2.1
  let m := splitTail S.parity (roundTail (product (triples c.1) (S.pub A t,d)) (c.2.2 a))
  S.decode o t H m.1 d ≠ m.2

omit [Fintype Sid] [DecidableEq Sid] in
theorem union_eq : Honest.failed sid S = ⋃ i : S.G, proj sid i ⁻¹' {p | fails S p} := by
  ext w
  simp only [Honest.failed,Set.mem_ofPred_eq,Decodes,not_forall,Set.mem_iUnion,Set.mem_preimage]
  apply exists_congr
  intro i
  dsimp only [parts,drawn,Ring.draw,Honest.packet,proj,fails]
  rw [show keys (table (localTable sid w.2)) w.1.s
    (first (table (localTable sid w.2)) S.pub w.1.r) i (w.1.r.choice i) =
    (S.pub ((table (localTable sid w.2)).matrix i) (w.1.r.secret i),
     (table (localTable sid w.2)).shifts w.1.s.ξ (w.1.r.choice i)) from
       Prod.ext (Protocol.selected_key _ _ _ _ _) rfl]

def perGroup (S : Suite) (p : PMF Coins) (q : PMF S.SK) : ℝ :=
  ((law (S := S) p q).toOuterMeasure {w | fails S w}).toReal

theorem batch [Fintype S.SK] :
    Honest.decoderError E sid enc key ≤ Fintype.card S.G * perGroup S enc.eval key.eval := by
  let m := Honest.tapes E enc key
  let e := {w | fails S w}
  have he (i : S.G) : m.toOuterMeasure (proj sid i ⁻¹' e) =
      (law (S := S) enc.eval key.eval).toOuterMeasure e := by
    rw [← PMF.toOuterMeasure_map_apply]
    exact congrArg (fun p : PMF (Input S) => p.toOuterMeasure e) (marginal E sid enc key i)
  have h := MeasureTheory.measure_iUnion_fintype_le m.toOuterMeasure
    (fun i : S.G => proj sid i ⁻¹' e)
  simp only [he,sum_const,card_univ, nsmul_eq_mul] at h
  have hf : (law (S := S) enc.eval key.eval).toOuterMeasure e ≠ ⊤ := by
    rw [PMF.toOuterMeasure_apply]
    exact PMF.tsum_coe_indicator_ne_top _ _
  have hr := ENNReal.toReal_mono (ENNReal.mul_ne_top (ENNReal.natCast_ne_top _) hf) h
  rw [Honest.decoderError,union_eq]
  simpa only [ENNReal.toReal_mul,ENNReal.toReal_natCast,perGroup] using hr

end QromOT.BatchOT.Grouped.Eight.Suite.Encoding.Decoding
