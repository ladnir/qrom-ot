import QromOT.Grouped.EightClock
import QromOT.Grouped.EightExecution
import QromOT.Global.Authenticated.AbsorbScope

/-! # Honest delivery with arbitrary quantum scheduling

The delivery game answers polls from the clock's ideal OT state. Its public
messages may still depend on the honest inputs. For fixed successful tapes
the two experiments agree even after any authorized foreign write.
-/
noncomputable section
namespace QromOT.BatchOT.Grouped.Eight.Suite.Encoding
open Cslib Cslib.Quantum Cslib.Crypto.Protocols.UC Cslib.Crypto.Protocols.UC.Quantum
open Cslib.Crypto.Protocols.UC.GlobalPort (outside)
open Cslib.Crypto.Protocols.UC.ProgrammableRO (Position)
open Cslib.Crypto.Protocols.UC.Quantum.ProgrammableRO (held State)
open QromOT.BatchOT.Global.AuthenticatedAbsorb

set_option synthInstance.maxSize 2600
set_option maxHeartbeats 1200000
variable {S : Suite} {Sid AQ AR W α : Type} {LA : ℕ → AQ → Type}
  (E : S.Encoding Sid) (sid : Sid) (C : Finset (Fin 2))

def allowed (Y : E.CallerProgram W α) :=
  ProbOracleComp.QueriesSatisfy (fun q => match q with
    | .inr ⟨.inr r,_⟩ => r.1 ∈ outside (held sid 2) Position.party C
    | _ => True) Y

theorem joint_allowed (A : E.RealAdv sid AQ AR LA) (Z : E.Caller sid C AQ AR LA)
    (k : ℕ) (z : List Bool) : E.allowed sid C (joint A C Z k z) :=
  by
    apply ProbOracleComp.QueriesSatisfy.mono (joint_scoped A C Z k z)
    rintro (op | ⟨i|r,e⟩) h <;> exact h

namespace Honest
variable {ι M Ref : Type} {I : ι → Type}

def observe (h : (i : ι) → M → PMF (I i × M)) (Y : ProbOracleComp I α) (s : M) :=
  (ProbOracleComp.runWith h Y s).map Prod.fst

theorem obs_draw (h : (i : ι) → M → PMF (I i × M)) (n : ℕ)
    (next : probOracleSpec I (.inl n) → ProbOracleComp I α) (s : M) :
    observe h (.liftBind (.inl n) next) s =
      (ProbComp.unifOracle n).bind fun a => observe h (next a) s := by
  unfold observe
  change (((ProbComp.unifOracle n).map (·,s)).bind
    fun a => ProbOracleComp.runWith h (next a.1) a.2).map Prod.fst = _
  rw [PMF.bind_map,PMF.map_bind]; rfl

theorem obs_step (h : (i : ι) → M → PMF (I i × M)) (q : ι)
    (next : I q → ProbOracleComp I α) (s : M) :
    observe h (.liftBind (.inr q) next) s =
      (h q s).bind fun a => observe h (next a.1) a.2 :=
  PMF.map_bind _ _ _


def delivery (F : Script S) : Model S Sid (Clock S × State Sid S.Value) where
  oracle := Prod.snd
  update s g := (s.1,g)
  classical
    | .inl (i,u) => fun (x,g) =>
      let y := inputStep i u x.ideal
      PMF.pure (y.1,accept y.2 x,g)
    | .inr (.inl _) => fun s => PMF.pure (.inl none,s)
    | .inr (.inr q) => fun (x,g) => PMF.pure (.inr (notice F q x),next q x,g)

variable [DecidableEq Sid] [Wires W] [Fintype Ref] [DecidableEq Ref]
  (T : S.Book) (r : S.TapeR) (s : S.TapeS)

/-- A single good draw suffices for the entire adaptive interaction. -/
theorem law (hc : Good T r s) (Y : E.CallerProgram W α) (ok : E.allowed sid ∅ Y)
    (x : Clock S) (g : State Sid S.Value) (hg : localTable sid g = T) (ρ : Device W Ref) :
    observe (E.kernel (plainReal sid ∅ S) W Ref) Y ((memory T r s x,g),ρ) =
      observe (E.kernel (delivery (script T r s)) W Ref) Y ((x,g),ρ) := by
  induction Y using OracleComp.induction generalizing x g ρ with
  | pure a => simp [observe]
  | query_bind q cont ih =>
    change observe _ (.liftBind q cont) _ = observe _ (.liftBind q cont) _
    have ho := OracleComp.QueriesSatisfy.liftBind_iff.mp ok
    rcases q with n | op | ⟨i | ⟨c,_|ws⟩,e⟩
    · rw [obs_draw,obs_draw]
      exact congrArg _ (funext fun a => ih a (ho.2 a) x g hg ρ)
    · rw [obs_step,obs_step,kernel,kernel,PMF.bind_map,PMF.bind_map]
      exact congrArg _ (funext fun a => ih a.1 (ho.2 a.1) x g hg a.2)
    · rcases i with ⟨i,u⟩|q|q
      · simp only [obs_step,kernel,plainReal,delivery,party_step,PMF.pure_map,PMF.pure_bind]
        exact ih _ (ho.2 _) _ g hg ρ
      · simp only [obs_step,kernel,plainReal,delivery,PMF.pure_map,PMF.pure_bind]
        exact ih _ (ho.2 _) x g hg ρ
      · simp only [obs_step,kernel,plainReal,delivery,hg,network_step T r s hc,
          PMF.pure_map,PMF.pure_bind]
        exact ih _ (ho.2 _) _ g hg ρ
    · rw [obs_step,obs_step,kernel,kernel,PMF.bind_map,PMF.bind_map]
      exact congrArg _ (funext fun a => ih () (ho.2 ()) x g hg a.2)
    · rw [obs_step,obs_step,kernel,kernel,PMF.pure_bind,PMF.pure_bind]
      exact ih _ (ho.2 _) x _ ((preserved sid g ∅ c ho.1 ws).trans hg) ρ

end Honest
end QromOT.BatchOT.Grouped.Eight.Suite.Encoding
