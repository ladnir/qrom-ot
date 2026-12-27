import QromOT.Grouped.EightSuspend
import QromOT.Grouped.EightSuffix
import QromOT.Grouped.AdaptiveSuffix
import QromOT.Grouped.FiniteCut

/-! # Statistical switching with the actual residual quantum register -/

noncomputable section
namespace QromOT.BatchOT.Grouped.Eight.Suite.Encoding
open Cslib Cslib.Quantum Cslib.Crypto.Protocols.UC Cslib.Crypto.Protocols.UC.Quantum
open Cslib.Crypto.Protocols.UC.Quantum.ProgrammableRO (State)
open Protocol QromOT.BatchOTq QromOT.BatchOT.Grouped.Eight.Ring
set_option synthInstance.maxSize 3000
set_option maxHeartbeats 1800000
variable {S : Suite}

open Cslib.Probability.PMF
open scoped Classical
open SenderGame
open Shape (mix_dist)
open Shape.Encoding (finite_rep cut_finite)
namespace Checkpoint
variable {Sid W Ref : Type} [DecidableEq Sid] [Wires W] [Fintype Ref] [DecidableEq Ref]
    (E : S.Encoding Sid) (sid : Sid) (T : S.Book) (k : S.KeysMsg)
    (Y : E.CallerProgram W Bool) (g : GlobalState S Sid) (ρ : Device W Ref)

abbrev Snapshot (S : Suite) (W Ref : Type) [Wires W] [Fintype Ref] :=
  Halt S W × Device W Ref

def mark : Halt S W → Option (Body S.G)
  | .inl _ => none
  | .inr a => some a.1.1.1

def snapshot := ProbOracleComp.runWith (closedHandler W) (cut E sid T k Y {} g) ρ

def finish (u : Snapshot S W Ref) (f : Rule S) : PMF Bool :=
  closed (continueWith f u.1) u.2

theorem reorder (p : PMF (Rule S)) :
    p.bind (game sid T k E Y ρ g) =
      (snapshot E sid T k Y g ρ).bind fun u => p.bind (finish u) := by
  unfold game closed
  simp only [splice,ProbOracleComp.runWith_bind,PMF.map_bind]
  rw [PMF.bind_comm]
  rfl

variable {d : ℕ} (K : SenderGame.Secrets S)
  (p q : PMF (Rule S))

def risk (T : S.Book) (k : S.KeysMsg) (K : Secrets S) (x : Option (Body S.G)) :=
  (x.map fun i => if badPacket T K k i then (1:ℝ) else 0).getD 0

theorem switch_mass
    (good : ∀ a : Request S, ¬badPacket T K k a.1.1 →
      dist (p.map (· a)) (q.map (· a)) ≤ suffixLoss S d) :
    dist (p.bind (game sid T k E Y ρ g)) (q.bind (game sid T k E Y ρ g)) ≤
      average ((snapshot E sid T k Y g ρ).map (mark ∘ Prod.fst)) (risk T k K) + suffixLoss S d := by
  have single (u : Snapshot S W Ref) :
      dist (p.bind (finish u)) (q.bind (finish u)) ≤ risk T k K (mark u.1) + suffixLoss S d := by
    rcases u with ⟨b|⟨a,r⟩,ψ⟩
    · change dist (p.bind fun _ => closed (pure b) ψ) (q.bind fun _ => closed (pure b) ψ)
        ≤ 0 + suffixLoss S d
      rw [PMF.bind_const,PMF.bind_const,dist_self,zero_add]
      exact suffix_nonneg
    · simp only [mark,risk,Option.map_some,Option.getD_some]
      split
      · exact (dist_le_one _ _).trans (le_add_of_nonneg_right suffix_nonneg)
      · rename_i h
        rw [zero_add]
        refine le_trans ?_ (good a h)
        have h' := dist_bind_le (p.map (· a)) (q.map (· a)) (fun x => closed (r x) ψ)
        rw [PMF.bind_map,PMF.bind_map] at h'
        exact h'
  rw [reorder,reorder]
  obtain ⟨Ω,inst,μ,f,h⟩ := finite_rep (snapshot E sid T k Y g ρ) (cut_finite _ _)
  rw [h,PMF.map_comp,PMF.bind_map,PMF.bind_map,average_map]
  refine (mix_dist μ _ _).trans ?_
  refine le_trans (Finset.sum_le_sum fun a _ => mul_le_mul_of_nonneg_left
    (single (f a)) ENNReal.toReal_nonneg) ?_
  simp only [average,mul_add,Finset.sum_add_distrib,← Finset.sum_mul,sum_toReal,one_mul,
    Function.comp_def,le_refl]

end Checkpoint
end QromOT.BatchOT.Grouped.Eight.Suite.Encoding
