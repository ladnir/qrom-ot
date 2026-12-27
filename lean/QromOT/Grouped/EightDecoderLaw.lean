import QromOT.Grouped.EightDecode
import QromOT.Grouped.EightLatticeLive

/-! # Exact marginal law of each honest decoder input -/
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

private theorem refresh {I : Type} [DecidableEq I] [Fintype I] {X : I → Type}
    [∀ i, Fintype (X i)] [∀ i, Nonempty (X i)] {Y : Type}
    (a : I) (f : (∀ i, X i) → PMF Y) :
    (𝒰 (∀ i, X i)).bind f =
      ((𝒰 (∀ i, X i)).bind fun d => (𝒰 (X a)).bind fun v => f (Function.update d a v)) := by
  let e := (show Function.Involutive (fun p : (∀ i, X i) × X a =>
    (Function.update p.1 a p.2,p.1 a)) from by
      rintro ⟨d,v⟩
      simp [Function.update_idem]).toPerm
  have h := uniformOfFintype_bind_bijective e.bijective
    (k := fun x => f x.1) (fun _ => rfl)
  simpa only [uniform_prod_bind,e,Function.Involutive.toPerm,Equiv.coe_fn_mk,PMF.bind_const] using h.symm

theorem triple (i : S.G) (n : Nonce) (a : Digit) {Y : Type}
    (f : Ring.Matrix → R × R → FieldVector → PMF Y) :
    ((𝒰 S.Book).bind fun T => f ((table T).matrix i) (table T).offset ((table T).shifts n a)) =
      ((𝒰 Ring.Matrix).bind fun A => (𝒰 (R × R)).bind fun o => (𝒰 FieldVector).bind (f A o)) := by
  let x : S.Address := ⟨.matrix,i⟩
  let y : S.Address := ⟨.offset,()⟩
  let z : S.Address := ⟨.shift,n,a⟩
  have hxy : x ≠ y := by intro h; have := congrArg Sigma.fst h; contradiction
  have hxz : x ≠ z := by intro h; have := congrArg Sigma.fst h; contradiction
  have hyz : y ≠ z := by intro h; have := congrArg Sigma.fst h; contradiction
  change ((𝒰 S.Book).bind fun T => f (T x) (T y) (T z)) = _
  rw [refresh (X := S.Value) z, refresh (X := S.Value) y, refresh (X := S.Value) x]
  simp only [Function.update_of_ne hxy,Function.update_of_ne hxz,Function.update_of_ne hyz,
    Function.update_self,PMF.bind_const]
  rfl

variable [Fintype S.SK]

private theorem sampled {I X Y : Type} [Fintype I] [DecidableEq I] [Fintype X]
    (p : ProbComp X) (i : I) (f : X → PMF Y) :
    ((samplePi (ι := I) p).eval.bind fun x => f (x i)) = p.eval.bind f := by
  rw [Receiver.Rows.samplePi_resample _ i]
  simp only [Function.update_self,PMF.bind_const]

theorem component (i : S.G) {Y : Type} (f : S.SK → Digit → Nonce → Coins → PMF Y) :
    ((initial enc key).eval.bind fun m => f (m.r.secret i) (m.r.choice i) m.s.ξ (m.s.coins i)) =
      (key.eval.bind fun t => (𝒰 Digit).bind fun a => (𝒰 Nonce).bind fun n =>
        enc.eval.bind (f t a n)) := by
  simp only [initial,ProbComp.eval_bind,ProbComp.eval_uniform,ProbComp.eval_pure,PMF.bind_bind,
    PMF.pure_bind,PMF.bind_const]
  rw [sampled key i (fun t => (𝒰 (S.G → Digit)).bind fun b =>
    (𝒰 Nonce).bind fun n => (samplePi (ι := S.G) enc).eval.bind fun c => f t (b i) n (c i))]
  refine congrArg _ (funext fun t => ?_)
  rw [← Passive.Tails.samplePi_uniform (ι := S.G) (α := Digit)]
  rw [sampled (ProbComp.uniform Digit) i (fun a => (𝒰 Nonce).bind fun n =>
    (samplePi (ι := S.G) enc).eval.bind fun c => f t a n (c i)),ProbComp.eval_uniform]
  exact congrArg _ (funext fun a => congrArg _ (funext fun n => sampled enc i (f t a n)))

end QromOT.BatchOT.Grouped.Eight.Suite.Encoding.Decoding
