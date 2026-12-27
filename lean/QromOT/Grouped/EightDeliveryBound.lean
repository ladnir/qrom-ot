import QromOT.Grouped.EightDelivery

/-! # A single decoding charge at the native execution boundary -/

noncomputable section
namespace QromOT.BatchOT.Grouped.Eight.Suite.Encoding.Honest
open Cslib Cslib.Quantum Cslib.Crypto.Protocols.UC Cslib.Crypto.Protocols.UC.Quantum
open Cslib.Crypto.Protocols.UC.Quantum.ProgrammableRO (State)
open QromOT.BatchOT.Global.AuthenticatedAbsorb
open QromOT.BatchOT.Grouped.Eight.Ring Protocol
open scoped Classical
set_option synthInstance.maxSize 3000
set_option maxHeartbeats 1200000

theorem on_good {X : Type} (μ : PMF X) (f h : X → PMF Bool) (bad : Set X)
    (he : ∀ x ∈ μ.support, x ∉ bad → f x = h x) :
    ((μ.bind f) true).toReal ≤ ((μ.bind h) true).toReal + (μ.toOuterMeasure bad).toReal := by
  have ht : μ.toOuterMeasure bad ≠ ⊤ := by
    rw [PMF.toOuterMeasure_apply]
    exact μ.tsum_coe_indicator_ne_top bad
  rw [← ENNReal.toReal_add ((μ.bind h).apply_ne_top _) ht]
  apply ENNReal.toReal_mono (ENNReal.add_ne_top.mpr ⟨(μ.bind h).apply_ne_top _,ht⟩)
  rw [PMF.bind_apply,PMF.bind_apply,PMF.toOuterMeasure_apply,← tsum_add]
  apply tsum_le_tsum
  intro x
  dsimp only
  by_cases hb : x ∈ bad
  · rw [Set.indicator_of_mem hb]
    exact le_add_left (mul_le_of_le_one_right (by positivity) ((f x).coe_le_one _))
  · by_cases hx : x ∈ μ.support
    · rw [he x hx hb]
      exact le_add_right le_rfl
    · have hz : μ x = 0 := not_ne_iff.mp hx
      simp [hz]

variable {S : Suite} {Sid W Ref : Type} (E : S.Encoding Sid) (sid : Sid)
  (enc : ProbComp Coins) (key : ProbComp S.SK)

theorem initial_support (m : S.Memory) (hm : m ∈ (initial enc key).eval.support) :
    m = ({r := m.r,s := m.s} : S.Memory) ∧ S.π m.s.difference = 1 := by
  simp only [initial,ProbComp.eval_bind,ProbComp.eval_pure,PMF.mem_support_bind_iff,
    PMF.support_pure,Set.mem_singleton_iff] at hm
  obtain ⟨_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,d,_,_,_,rfl⟩ := hm
  exact ⟨rfl,d.property⟩

variable [Fintype Sid] [DecidableEq Sid]
abbrev Draw (S : Suite) (Sid : Type) := S.Memory × State Sid S.Value

def tapes : PMF (Draw S Sid) :=
  (E.setup 0).init.eval.bind fun g => (initial enc key).eval.map (·,g)

/-- Failure is a property of the initial tapes and table only. -/
def failed (sid : Sid) (S : Suite) : Set (Draw S Sid) :=
  {w | let T := localTable sid w.2
       ¬ Decodes (table T) S.decode S.parity w.1.r w.1.s (packet T w.1.r)}

def decoderError : ℝ := ((tapes E enc key).toOuterMeasure (failed sid S)).toReal

variable [Wires W] [Fintype Ref] [DecidableEq Ref]
  (Y : E.CallerProgram W Bool) (ρ : Device W Ref)

def transcript (w : Draw S Sid) : PMF Bool :=
  let F := script (localTable sid w.2) w.1.r w.1.s
  observe (E.kernel (delivery F) W Ref) Y ((.start none none,w.2),ρ)

theorem exact_on_good (ok : E.allowed sid ∅ Y) (w : Draw S Sid)
    (hw : w ∈ (tapes E enc key).support) (hs : w ∉ failed sid S) :
    observe (E.kernel (plainReal sid ∅ S) W Ref) Y (w,ρ) = transcript E sid Y ρ w := by
  obtain ⟨m,g⟩ := w
  unfold tapes at hw
  rw [PMF.mem_support_bind_iff] at hw
  obtain ⟨g',_,hw⟩ := hw
  obtain ⟨u,hu,h⟩ := (PMF.mem_support_map_iff ..).mp hw
  have e : u = m := (Prod.mk.inj h).1
  subst u
  obtain ⟨hm,ho⟩ := initial_support enc key m hu
  have hc : Good (localTable sid g) m.r m.s := ⟨not_not.mp hs,ho⟩
  refine Eq.trans ?_ (law E sid _ _ _ hc Y ok (.start none none) g rfl ρ)
  exact congrArg (fun v => observe (E.kernel (plainReal sid ∅ S) W Ref) Y ((v,g),ρ)) hm

/-- Arbitrarily many polls and quantum queries cost no extra correctness
error. The transcript still uses the real messages and secret inputs. -/
theorem delivery_bound {AQ AR : Type} {LA : ℕ → AQ → Type}
    (A : E.RealAdv sid AQ AR LA) (Z : E.Caller sid ∅ AQ AR LA) (k : ℕ) (z : List Bool) :
    let Y := joint A ∅ Z
    |(Quantum.GlobalPort.exec E.setup (E.real sid enc key) A ∅ Z k z true).toReal -
      (((tapes E enc key).bind (transcript E sid (Y k z) (Y.init k z))) true).toReal| ≤
        decoderError E sid enc key := by
  dsimp only
  rw [real_exec]
  unfold backend
  rw [QMachine.comp_init_eval]
  let Y := joint A ∅ Z
  let f := fun w : Draw S Sid =>
    observe (E.kernel (plainReal sid ∅ S) _ _) (Y k z) (w,Y.init k z)
  let h := transcript E sid (Y k z) (Y.init k z)
  let μ := tapes E enc key
  have he : ∀ w ∈ μ.support, w ∉ failed sid S → f w = h w :=
    exact_on_good E sid enc key _ _ (joint_allowed E sid ∅ A Z k z)
  change |((μ.bind f) true).toReal - ((μ.bind h) true).toReal| ≤ (μ.toOuterMeasure (failed sid S)).toReal
  have e₁ := on_good μ f h _ he
  have e₂ := on_good μ h f (failed sid S) (fun w a b => (he w a b).symm)
  exact abs_sub_le_iff.mpr ⟨by linarith, by linarith⟩

end QromOT.BatchOT.Grouped.Eight.Suite.Encoding.Honest
