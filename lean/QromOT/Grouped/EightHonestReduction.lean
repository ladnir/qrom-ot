import QromOT.Grouped.EightShadow
import QromOT.Grouped.EightIdealExecution

/-! # Honest simulation reduces to hiding the public transcript

The ideal clock answers the actual inputs. Only the simulator's local
inputs are replaced by zero, with the same readiness pattern. -/
noncomputable section
namespace QromOT.BatchOT.Grouped.Eight.Suite.Encoding.Honest
open Cslib Cslib.Quantum Cslib.Crypto.Protocols.UC Cslib.Crypto.Protocols.UC.Quantum
open Cslib.Crypto.Protocols.UC.Quantum.ProgrammableRO (State)
open QromOT.BatchOT.Global.AuthenticatedAbsorb
open QromOT.BatchOT.Grouped.Eight.Ring Protocol
set_option synthInstance.maxSize 3000
set_option maxHeartbeats 1200000
variable {S : Suite} {Sid W Ref α : Type} (E : S.Encoding Sid) (sid : Sid)
  [DecidableEq Sid] [Wires W] [Fintype Ref] [DecidableEq Ref]
  (T : S.Book) (r : S.TapeR) (s : S.TapeS)

theorem shadow_law (hc : Good T r s) (Y : E.CallerProgram W α) (ok : E.allowed sid ∅ Y)
    (x : Clock S) (m : S.Memory) (hm : refresh x m = shadow T r s x)
    (g : State Sid S.Value) (hg : localTable sid g = T) (ρ : Device W Ref) :
    observe (E.kernel (plainIdeal sid ∅ Sim.honest) W Ref) Y ((m,x.ideal,g),ρ) =
      observe (E.kernel (delivery (hidden (script T r s))) W Ref) Y ((x,g),ρ) := by
  induction Y using OracleComp.induction generalizing x m g ρ with
  | pure a => simp [observe]
  | query_bind q cont ih =>
    change observe _ (.liftBind q cont) _ = observe _ (.liftBind q cont) _
    have ho := OracleComp.QueriesSatisfy.liftBind_iff.mp ok
    rcases q with n | op | ⟨i | ⟨c,_|ws⟩,e⟩
    · rw [obs_draw,obs_draw]
      exact congrArg _ (funext fun a => ih a (ho.2 a) x m hm g hg ρ)
    · rw [obs_step,obs_step,kernel,kernel,PMF.bind_map,PMF.bind_map]
      exact congrArg _ (funext fun a => ih a.1 (ho.2 a.1) x m hm g hg a.2)
    · rcases i with ⟨i,u⟩|q|q
      · simp only [obs_step,kernel,plainIdeal,delivery,Finset.notMem_empty,↓reduceIte,
          PMF.pure_map,PMF.pure_bind]
        have h := ih (inputStep i u x.ideal).1 (ho.2 _) _ m
          (refresh_party T r s x i u m hm) g hg ρ
        rw [input_ideal] at h
        exact h
      · simp only [obs_step,kernel,plainIdeal,delivery,PMF.pure_map,PMF.pure_bind]
        exact ih _ (ho.2 _) x m hm g hg ρ
      · have h := mirror T r s x sid g q m hm hg hc
        unfold Sim.Executes at h
        simp only [obs_step,kernel,plainIdeal,delivery,h,PMF.pure_map,PMF.pure_bind]
        exact ih _ (ho.2 _) (next q x) _ (refresh_shadow T r s _) g hg ρ
    · rw [obs_step,obs_step,kernel,kernel,PMF.bind_map,PMF.bind_map]
      exact congrArg _ (funext fun a => ih () (ho.2 ()) x m hm g hg a.2)
    · rw [obs_step,obs_step,kernel,kernel,PMF.pure_bind,PMF.pure_bind]
      exact ih _ (ho.2 _) x m hm _ ((preserved sid g ∅ c ho.1 ws).trans hg) ρ

variable [Fintype Sid] (enc : ProbComp Coins) (key : ProbComp S.SK)
  (Y : E.CallerProgram W Bool) (ρ : Device W Ref)

def zeroTranscript (w : Draw S Sid) : PMF Bool :=
  let F := hidden (script (localTable sid w.2) w.1.r w.1.s)
  observe (E.kernel (delivery F) W Ref) Y ((.start none none,w.2),ρ)

theorem shadow_on_good (ok : E.allowed sid ∅ Y) (w : Draw S Sid)
    (hw : w ∈ (tapes E enc key).support) (hs : w ∉ failed sid S) :
    observe (E.kernel (plainIdeal sid ∅ Sim.honest) W Ref) Y ((w.1,{},w.2),ρ) =
      zeroTranscript E sid Y ρ w := by
  obtain ⟨m,g⟩ := w
  unfold tapes at hw
  rw [PMF.mem_support_bind_iff] at hw
  obtain ⟨g',_,hw⟩ := hw
  obtain ⟨u,hu,h⟩ := (PMF.mem_support_map_iff ..).mp hw
  have e : u = m := (Prod.mk.inj h).1
  subst u
  obtain ⟨hm,ho⟩ := initial_support enc key m hu
  have hc : Good (localTable sid g) m.r m.s := ⟨not_not.mp hs,ho⟩
  exact shadow_law E sid _ _ _ hc Y ok (.start none none) m
    (by
      conv => lhs; rw [hm]
      rfl) g rfl ρ

variable {AQ AR : Type} {LA : ℕ → AQ → Type}

def simulator (A : E.RealAdv sid AQ AR LA) : E.IdealAdv sid AQ AR LA :=
  Global.AuthenticatedAbsorb.compSim A (E.server sid (initial enc key) Sim.honest)

theorem ideal_bound (A : E.RealAdv sid AQ AR LA) (Z : E.Caller sid ∅ AQ AR LA)
    (k : ℕ) (z : List Bool) :
    let Y := joint A ∅ Z
    |(Quantum.GlobalPort.exec E.setup (E.ideal sid) (simulator E sid enc key A) ∅ Z k z true).toReal -
      (((tapes E enc key).bind (zeroTranscript E sid (Y k z) (Y.init k z))) true).toReal| ≤
        decoderError E sid enc key := by
  dsimp only
  unfold simulator
  rw [ideal_exec]
  let Y := joint A ∅ Z
  let f := fun w : Draw S Sid =>
    observe (E.kernel (plainIdeal sid ∅ Sim.honest) _ _) (Y k z) ((w.1,{},w.2),Y.init k z)
  let h := zeroTranscript E sid (Y k z) (Y.init k z)
  let μ := tapes E enc key
  have he : ∀ w ∈ μ.support, w ∉ failed sid S → f w = h w :=
    shadow_on_good E sid enc key _ _ (joint_allowed E sid ∅ A Z k z)
  have e₁ := on_good μ f h _ he
  have e₂ := on_good μ h f (failed sid S) (fun w a b => (he w a b).symm)
  have b : |((μ.bind f) true).toReal - ((μ.bind h) true).toReal| ≤ decoderError E sid enc key := by
    unfold decoderError
    exact abs_sub_le_iff.mpr ⟨by linarith, by linarith⟩
  unfold play
  rw [PMF.bind_bind]
  unfold μ tapes at b
  rw [PMF.bind_bind] at b
  simpa only [PMF.bind_map] using! b

/-- Both endpoints reduced to the difference between two public scripts.
The remaining term is an explicit transcript experiment, with no simulated
access to either party's inputs. -/
theorem honest_reduction (A : E.RealAdv sid AQ AR LA) (Z : E.Caller sid ∅ AQ AR LA)
    (k : ℕ) (z : List Bool) :
    let Y := joint A ∅ Z
    let score := fun p : Draw S Sid → PMF Bool => (((tapes E enc key).bind p) true).toReal
    |(Quantum.GlobalPort.exec E.setup (E.real sid enc key) A ∅ Z k z true).toReal -
      (Quantum.GlobalPort.exec E.setup (E.ideal sid) (simulator E sid enc key A) ∅ Z k z true).toReal| ≤
      decoderError E sid enc key +
        |score (transcript E sid (Y k z) (Y.init k z)) -
          score (zeroTranscript E sid (Y k z) (Y.init k z))| + decoderError E sid enc key := by
  dsimp only
  have hr := delivery_bound E sid enc key A Z k z
  have hi := ideal_bound E sid enc key A Z k z
  dsimp only at hr hi
  exact (abs_sub_le _ _ _).trans (add_le_add
    ((abs_sub_le _ _ _).trans (add_le_add hr le_rfl)) ((abs_sub_comm ..).le.trans hi))

end QromOT.BatchOT.Grouped.Eight.Suite.Encoding.Honest
