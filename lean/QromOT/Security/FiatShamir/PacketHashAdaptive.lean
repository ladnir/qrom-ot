import QromOT.Security.OracleSimulation.TableHandler
import CslibFrontier.Probability.KWiseIndependent.Polynomial

/-! # Bounded independence for adaptive quantum executions

An entry of a locally queried amplitude gains at most one table coordinate.
A classical read can select an arbitrary continuation. The score of the
final measurement is quadratic in the amplitudes. -/

noncomputable section
namespace QromOT.PacketHash.Adaptive
open Cslib Cslib.Quantum Cslib.Probability Cslib.Quantum.TableRegister Cslib.Quantum.PurifiedOracle
open Cslib.Crypto.Protocols.UC.Quantum Cslib.Crypto.Protocols.UC.Quantum.OracleHistory
open Finset
open scoped BigOperators
variable {X Y : Type}

/-- Finite sums of functions, each of which depends on at most d table entries. -/
private inductive Degree (d : ℕ) : ((X → Y) → ℂ) → Prop
  | localTerm (s : Finset X) (hs : s.card ≤ d) (f : (X → Y) → ℂ)
      (hf : ∀ t u, (∀ x ∈ s, t x = u x) → f t = f u) : Degree d f
  | add {f g} : Degree d f → Degree d g → Degree d (fun t => f t + g t)

private theorem Degree.const (d : ℕ) (z : ℂ) : Degree (X := X) (Y := Y) d (fun _ => z) :=
  .localTerm ∅ (by simp) _ fun _ _ _ => rfl

private theorem Degree.mono {d e : ℕ} {f : (X → Y) → ℂ} (p : Degree d f) (le : d ≤ e) : Degree e f := by
  induction p with
  | localTerm s hs f hf => exact .localTerm s (hs.trans le) f hf
  | add _ _ ih jh => exact ih.add jh

private theorem Degree.conj {d : ℕ} {f : (X → Y) → ℂ} (p : Degree d f) :
    Degree d (fun t => star (f t)) := by
  induction p with
  | localTerm s hs f hf => exact .localTerm s hs _ fun t u h => congrArg star (hf t u h)
  | add _ _ ih jh => simpa only [star_add] using ih.add jh

private theorem Degree.mul {d e : ℕ} {f g : (X → Y) → ℂ} (p : Degree d f) (r : Degree e g) :
    Degree (d+e) (fun t => f t * g t) := by
  classical
  induction p with
  | localTerm s hs f hf =>
    induction r with
    | localTerm u hu g hg =>
      exact .localTerm (s ∪ u) ((card_union_le _ _).trans (Nat.add_le_add hs hu)) _ fun T U h =>
        congrArg₂ (·*·) (hf T U fun x hx => h x (mem_union_left _ hx))
          (hg T U fun x hx => h x (mem_union_right _ hx))
    | add _ _ ih jh => simpa only [mul_add] using ih.add jh
  | add _ _ ih jh => simpa only [add_mul] using ih.add jh

private theorem Degree.sum {ι : Type} [Fintype ι] {d : ℕ} (f : ι → (X → Y) → ℂ)
    (p : ∀ i, Degree d (f i)) : Degree d (fun t => ∑ i, f i t) := by
  classical
  generalize (univ : Finset ι) = s
  induction s using Finset.induction_on with
  | empty => simpa using Degree.const (X := X) (Y := Y) d 0
  | insert i s hi ih => simpa only [sum_insert hi] using (p i).add ih

private theorem Degree.expect {D : Type} [Fintype D] [Fintype X] [DecidableEq X] [Fintype Y] [Nonempty Y]
    [DecidableEq Y] {d : ℕ} {H : D → X → Y} (ind : IsKWiseIndependentHash d H)
    {f : (X → Y) → ℂ} (hf : Degree d f) : (𝔼 c, f (H c)) = 𝔼 t : X → Y, f t := by
  classical
  induction hf with
  | add _ _ ih jh => simp only [Finset.expect_add_distrib,ih,jh]
  | localTerm s hs f localEq =>
    let g (u : s → Y) := f (fun x => if h : x ∈ s then u ⟨x,h⟩ else Classical.ofNonempty)
    have eqn (t : X → Y) : f t = g (fun x => t x.val) :=
      localEq _ _ fun x hx => by simp [hx]
    simp only [eqn]
    exact (ind.expect_restrict hs g).trans
      ((isKWiseIndependentHash_id (X := X) (Y := Y) d).expect_restrict hs g).symm

variable [Fintype X] [DecidableEq X]
omit [DecidableEq X] in
private theorem gateDegree {D : Type} [Fintype D] [DecidableEq D]
    {M : (X → Y) → Matrix D D ℂ} {A : Option X → Matrix D D ℂ}
    (hm : IsLocalKraus (fun (_ : Unit) t => M t) A) (i j : D) : Degree 1 (fun t => M t i j) := by
  have eqn (t : X → Y) : M t i j = ∑ x, (M t * A x) i j := by
    rw [← Matrix.sum_apply, ← Finset.mul_sum, hm.sum_eq_one, Matrix.mul_one]
  simp only [eqn]
  apply Degree.sum
  intro x
  cases x with
  | none =>
    exact .localTerm ∅ (by simp) _ fun t u _ => congrArg (fun m : Matrix D D ℂ => m i j) (hm.local_none () t u)
  | some x =>
    exact .localTerm {x} (by simp) _ fun t u h => congrArg (fun m : Matrix D D ℂ => m i j) (hm.local_some () x t u (h x (by simp)))

omit [Fintype X] [DecidableEq X] in
private theorem applyDegree {D : Type} [Fintype D] [DecidableEq D] {d e : ℕ}
    (M : (X → Y) → Matrix D D ℂ) (u : (X → Y) → EuclideanSpace ℂ D)
    (hm : ∀ i j, Degree d (fun t => M t i j)) (hu : ∀ j, Degree e (fun t => u t j)) (i : D) :
    Degree (d+e) (fun t => ((M t).toEuclideanLin (u t)) i) := by
  exact Degree.sum (fun j t => M t i j * u t j) fun j => (hm i j).mul (hu j)

omit [Fintype X] [DecidableEq X] in
private theorem normDegree {D : Type} [Fintype D] {d : ℕ} (u : (X → Y) → EuclideanSpace ℂ D)
    (hu : ∀ j, Degree d (fun t => u t j)) : Degree (d+d) (fun t => ((‖u t‖^2 : ℝ) : ℂ)) := by
  simp only [EuclideanSpace.norm_sq_eq, Complex.ofReal_sum, Complex.ofReal_pow]
  convert Degree.sum (fun j t => star (u t j) * u t j) (fun j => (hu j).conj.mul (hu j)) using 2
  apply Finset.sum_congr rfl
  intro j _
  rw [← Complex.ofReal_pow, Complex.sq_norm, Complex.normSq_eq_conj_mul_self]
  rfl

variable {W Ref α : Type} [Wires W] [Fintype Ref] [DecidableEq Ref] [Fintype Y] [DecidableEq Y]

omit [DecidableEq X] in
private theorem scoreDegree {q : ℕ} {p : (X → Y) → ProbOracleComp (ClosedPorts W) α}
    (hp : TableLocal (Val := fun _ : X => Y) Ref q p) (score : α → ℝ) (d : ℕ)
    (u : (X → Y) → EuclideanSpace ℂ (ClosedDev W Ref))
    (hu : ∀ j, Degree d (fun t => u t j)) :
    Degree (2*(q+d)) (fun t => (histMass (p t) (u t) score : ℂ)) := by
  classical
  induction hp generalizing d u with
  | pure a =>
    simp only [histMass_pure,Complex.ofReal_mul]
    exact ((Degree.const 0 (score a)).mul (normDegree u hu)).mono (by omega)
  | mono h _ ih => exact (ih d u hu).mono (by omega)
  | sample k cont _ ih =>
    simp only [histMass_sample,Complex.ofReal_sum,Complex.ofReal_mul]
    apply Degree.sum
    intro i
    exact ((Degree.const 0 _).mul (ih i d u hu)).mono (by omega)
  | same w U cont _ ih =>
    simp only [histMass_unitary]
    apply ih
    intro j
    exact (applyDegree (fun _ => placedGate Ref w U) u
      (fun i l => Degree.const 0 _) hu j).mono (by omega)
  | measure w cont _ ih =>
    simp only [histMass_measure,Complex.ofReal_sum]
    apply Degree.sum
    intro x
    apply ih x
    intro j
    exact (applyDegree (fun _ => placedOutcome Ref w x) u
      (fun i l => Degree.const 0 _) hu j).mono (by omega)
  | query w U A hU cont _ ih =>
    simp only [histMass_unitary]
    apply Degree.mono (ih (1+d) (fun t => (placedGate Ref w (U t)).toEuclideanLin (u t))
      (applyDegree _ u (gateDegree hU) hu))
    omega
  | read x cont _ ih =>
    have sel (y : Y) : Degree (X := X) (Y := Y) 1 (fun t => if t x = y then 1 else 0) :=
      .localTerm {x} (by simp) _ fun t v h => by rw [h x (by simp)]
    have sum := Degree.sum (fun y t => (if t x = y then (1:ℂ) else 0) *
      (histMass (cont y t) (u t) score : ℂ)) (fun y => (sel y).mul (ih y d u hu))
    simpa only [ite_mul,one_mul,zero_mul,Finset.sum_ite_eq,mem_univ,ite_true] using sum.mono
      (show 1 + 2*(_+d) ≤ 2*((_+1)+d) by omega)

/-- Equality of the expected score of a native, adaptive table-local program.
The initial register may be entangled with an untouched reference. -/
theorem expected_histMass [Nonempty Y] {D : Type} [Fintype D] {q : ℕ}
    {p : (X → Y) → ProbOracleComp (ClosedPorts W) α}
    (hp : TableLocal (Val := fun _ : X => Y) Ref q p) {H : D → X → Y}
    (ind : IsKWiseIndependentHash (2*q) H)
    (u : EuclideanSpace ℂ (ClosedDev W Ref)) (score : α → ℝ) :
    (𝔼 c, histMass (p (H c)) u score) = 𝔼 t : X → Y, histMass (p t) u score := by
  have hd := scoreDegree hp score 0 (fun _ => u) (fun j => Degree.const 0 (u j))
  simp only [Nat.add_zero] at hd
  have eqn := hd.expect ind
  apply Complex.ofReal_injective
  simpa [Finset.expect,Complex.real_smul] using eqn

/-- The native output distribution agrees for arbitrary initial mixed states
and all adaptive measurements and classical reads in the table-local program. -/
theorem seeded_run [Nonempty Y] [Fintype α] {D : Type} [Fintype D] [Nonempty D] {q : ℕ}
    {p : (X → Y) → ProbOracleComp (ClosedPorts W) α}
    (hp : TableLocal (Val := fun _ : X => Y) Ref q p) {H : D → X → Y}
    (ind : IsKWiseIndependentHash (2*q) H)
    (ρ : DeviceState (Wires.card W) Ref Unit) :
    (ProbComp.uniform D).eval.bind (fun c => (ProbOracleComp.runWith (closedHandler W) (p (H c)) ρ).map Prod.fst) =
      (ProbComp.uniform (X → Y)).eval.bind (fun t => (ProbOracleComp.runWith (closedHandler W) (p t) ρ).map Prod.fst) := by
  classical
  obtain ⟨w,ψ,hn,mix⟩ := map_fst_runWith_closedHandler_eq_bind_pure ρ
  simp_rw [mix]
  rw [PMF.bind_comm]
  conv_rhs => rw [PMF.bind_comm]
  apply congrArg (PMF.bind _)
  funext i
  ext a
  apply (ENNReal.toReal_eq_toReal_iff' (PMF.apply_ne_top _ _) (PMF.apply_ne_top _ _)).mp
  have he := expected_histMass hp ind (ψ i) (fun x => if a = x then 1 else 0)
  simp only [histMass_eq_sum_runWith _ _ (hn i),ite_mul,one_mul,zero_mul,Finset.sum_ite_eq,
    mem_univ,ite_true] at he
  have avg {I : Type} [Fintype I] [Nonempty I] (v : I → PMF α) :
      (((ProbComp.uniform I).eval.bind v) a).toReal = 𝔼 j, (v j a).toReal := by
    simp only [ProbComp.eval_uniform, PMF.bind_apply,tsum_fintype,
      Cslib.Probability.PMF.uniformOfFintype_apply]
    rw [ENNReal.toReal_sum]
    · simp [Finset.expect,Finset.mul_sum,ENNReal.toReal_mul,NNRat.smul_def]
    · intro j _
      exact ENNReal.mul_ne_top (by simp) (PMF.apply_ne_top _ _)
  rw [avg,avg]
  exact he

end QromOT.PacketHash.Adaptive

namespace QromOT.PacketHash.Adaptive
open Cslib Cslib.Quantum Cslib.Probability Cslib.Quantum.TableRegister Cslib.Quantum.PurifiedOracle
open Cslib.Crypto.Protocols.UC.Quantum Cslib.Crypto.Protocols.UC.Quantum.OracleHistory

/-! ### Replacing the table law of a table-local machine

A closed machine whose state is a table and a rest, with table-local activations
(`HandlerTableLocal`), keeps the law of every bounded caller's output when
its uniform table is drawn from any law that fools table-local families of the
caller's budget. The rest keeps its law and stays independent of the table. Only
the initial law changes: the state space and the activations are the same. -/

open QromOT.BatchOT (HandlerTableLocal gatesTableLocal_runFrom)

section Reinit
variable {X : Type} [Fintype X] [DecidableEq X] {Val : X → Type} [∀ x, Fintype (Val x)]
  [∀ x, DecidableEq (Val x)] [∀ x, Nonempty (Val x)]
  {O ιE : Type} [Wires O] {LE : ιE → Type} {Rp : ιE → Type}

/-- The machine `M` with its initial law replaced by `init`. -/
def reinit (M : QMachine O (fun _ : Empty => Empty) OracleSpec.empty LE Rp)
    (init : ProbComp M.State) : QMachine O (fun _ : Empty => Empty) OracleSpec.empty LE Rp :=
  { M with init := init }

omit [∀ x, DecidableEq (Val x)] in
/-- **Generic replacement of the table law.** Let `M` be table-local with at most `cost q`
queries and reads per activation, and `Z` a caller whose calls cost at most `q`. If the
initial law `init` draws the table from `ν` and the rest from `μ`, independently, and `ν`
fools every table-local family of budget `q` on the joint register from the caller's
state, then `Z` has the same output law against `reinit M init` as against `M`. -/
theorem run_reinit_of_fools {β : Type} {M : QMachine O (fun _ : Empty => Empty) OracleSpec.empty LE Rp}
    {Rest : Type} {e : M.State ≃ Table Val × Rest} {μ : PMF Rest} {cost : ιE → ℕ}
    (hM : HandlerTableLocal M Rest e μ cost) (ν : PMF (Table Val)) (init : ProbComp M.State)
    (hinit : init.eval = ν.bind fun T => μ.map fun r => e.symm (T, r))
    {WZ : Type} [Wires WZ] {Ref : Type} [Fintype Ref] [DecidableEq Ref]
    {Z : ProbOracleComp (QPorts WZ LE Rp) β} {q : ℕ}
    (hZ : OracleComp.IsCostBounded (portCost cost) Z q) (ρ : DeviceState (Wires.card WZ) Ref Unit)
    (hν : ∀ p : Table Val → ProbOracleComp (ClosedPorts (WZ ⊕ O)) β, TableLocal Ref q p →
      ν.bind (fun T => (ProbOracleComp.runWith (closedHandler (WZ ⊕ O)) (p T)
        (zeroExtend ρ (Wires.card O))).map Prod.fst) =
      (Cslib.Probability.PMF.uniformOfFintype (Table Val)).bind (fun T =>
        (ProbOracleComp.runWith (closedHandler (WZ ⊕ O)) (p T)
          (zeroExtend ρ (Wires.card O))).map Prod.fst)) :
    (reinit M init).run Z ρ = M.run Z ρ := by
  have run' : (reinit M init).run Z ρ = init.eval.bind fun s =>
      (ProbOracleComp.runWith (closedHandler (WZ ⊕ O)) (Prod.fst <$> (M.host WZ).runFrom Z s)
        (zeroExtend ρ (Wires.card O))).map Prod.fst :=
    QMachine.run_eq_bind (reinit M init) Z ρ
  rw [run', QMachine.run_eq_bind, hinit, hM.init, PMF.bind_bind, PMF.bind_bind]
  simp only [PMF.bind_map]
  rw [PMF.bind_comm, PMF.bind_comm (Cslib.Probability.PMF.uniformOfFintype (Table Val))]
  apply congrArg (PMF.bind μ)
  funext r
  have local_r : TableLocal Ref q fun T => Prod.fst <$> (M.host WZ).runFrom Z (e.symm (T, r)) := by
    refine ((gatesTableLocal_runFrom hM hZ r).map Prod.fst
      (P' := fun b => ∃ a, ∀ T, b T = a) ?_).toTableLocal Ref fun _ hb => hb
    rintro b ⟨y, r', hb⟩
    exact ⟨y, fun T => congrArg Prod.fst (hb T)⟩
  exact hν _ local_r

/-- **The seeded instance**: the table `H c` of a uniform seed `c`, for a `2q`-wise
independent family `H`, replaces the uniform table of a table-local machine for every
caller of budget `q`, from every initial state of its wires. -/
theorem run_reinit_seeded {Y β : Type} [Fintype Y] [DecidableEq Y] [Nonempty Y] [Fintype β]
    {M : QMachine O (fun _ : Empty => Empty) OracleSpec.empty LE Rp}
    {Rest : Type} {e : M.State ≃ Table (fun _ : X => Y) × Rest} {μ : PMF Rest} {cost : ιE → ℕ}
    (hM : HandlerTableLocal M Rest e μ cost) {D : Type} [Fintype D] [Nonempty D]
    {q : ℕ} {H : D → X → Y} (ind : IsKWiseIndependentHash (2*q) H) (init : ProbComp M.State)
    (hinit : init.eval = (ProbComp.uniform D).eval.bind fun c => μ.map fun r => e.symm (H c, r))
    {WZ : Type} [Wires WZ] {Ref : Type} [Fintype Ref] [DecidableEq Ref]
    {Z : ProbOracleComp (QPorts WZ LE Rp) β}
    (hZ : OracleComp.IsCostBounded (portCost cost) Z q) (ρ : DeviceState (Wires.card WZ) Ref Unit) :
    (reinit M init).run Z ρ = M.run Z ρ := by
  refine run_reinit_of_fools hM ((ProbComp.uniform D).eval.map H) init ?_ hZ ρ ?_
  · rw [hinit, PMF.bind_map]
    rfl
  · intro p hp
    rw [PMF.bind_map]
    have h := seeded_run hp ind (zeroExtend ρ (Wires.card O))
    rw [ProbComp.eval_uniform (X → Y)] at h
    exact h

end Reinit

end QromOT.PacketHash.Adaptive
