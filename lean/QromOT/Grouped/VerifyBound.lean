import QromOT.Grouped.ObserveBody

/-! # The complete adaptive packet-check loss, including arbitrary resumption -/

noncomputable section
namespace QromOT.BatchOT.Grouped.Shape.Encoding
open Cslib Cslib.Quantum Cslib.Crypto.Protocols.UC Cslib.Crypto.Protocols.UC.Quantum
open Cslib.Crypto.Protocols.UC.Quantum.ProgrammableRO (State)
open QromOT.BatchOTq
set_option synthInstance.maxSize 2400
set_option maxHeartbeats 900000
variable {P : Params} {S : Shape P}

namespace Checkpoint
open Finset FS General.Realization.AsymFS Cslib.Probability.PMF
open scoped Classical BigOperators
local notation "𝒰" => Cslib.Probability.PMF.uniformOfFintype
variable {Sid W Ref : Type} [DecidableEq Sid]
    (E : S.Encoding Sid) (sid : Sid) (T : S.Table) (k : S.First) (z : S.Masks)
    (K : S.G → S.A → P.KeyCoins) (r : S.Receiver)

def simulated (b : S.G → S.A) (u : Correction P) : Rule S := fun a =>
  (verify T (branch K r b) (T ⟨.first,k⟩) a.1).map fun _ => lastIdeal T k a.1 K a.2 b u

variable [Nonempty (S.G → S.A)] [Nonempty P.OutSeed]

def actualRules : PMF (Rule S) :=
  (𝒰 (S.G → S.A)).bind fun b => (𝒰 P.OutSeed).map fun u =>
    realRule T k (branch K {r with matrix := u} b)

def idealRules : PMF (Rule S) :=
  (𝒰 (S.G → S.A)).bind fun b => (idealThird P).map (simulated T k K r b)

variable {d : ℕ} (M : OutputSpec P d) [Wires W] [Fintype Ref] [DecidableEq Ref]
    (Y : E.CallerProgram W Bool) (g : GlobalState S Sid) (ρ : Device W Ref)

include M in
theorem pointwise (a : Request S) (h : ¬badPacket T K k a.1.1) :
    dist ((actualRules T k K r).map (· a)) ((idealRules T k K r).map (· a)) ≤ suffixLoss S d := by
  simp only [actualRules,idealRules,PMF.map_bind,PMF.map_comp]
  exact suffix_bound M T k a.1 K r a.2 h

def keyStage (laws : S.Table → PMF (Rule S)) :=
  let U := patched T k z K
  (laws U).bind (game sid U k E Y ρ g)

variable [Nonempty P.Seed] [Nonempty (CheckSlice P)] [Nonempty S.Table]

include M in
theorem verify_bound {sec Q : ℕ}
    (b : CountBudget sec (Fintype.card P.Seed) (Fintype.card (Dig P)) (Fintype.card S.Pattern))
    (hrate : ∀ v : S.Pattern, b.sliceDen * (univ.filter (badSlice v)).card ≤
      b.sliceNum * Fintype.card (CheckSlice P))
    (hq : OracleComp.IsCostBounded (E.count W) Y Q) :
    dist ((𝒰 S.Table).bind fun U => keyStage E sid U k z K Y g ρ (fun V => actualRules V k K r))
      ((𝒰 S.Table).bind fun U => keyStage E sid U k z K Y g ρ (fun V => idealRules V k K r)) ≤
        ((2 * (Q : ℝ) + 1)^2 + 2) / (2 : ℝ)^sec + suffixLoss S d := by
  refine (mix_mean _ _).trans ?_
  refine le_trans (expect_le_expect fun U _ => switch_mass E sid (patched U k z K) k Y g ρ K
    _ _ (pointwise _ k K r M)) ?_
  rw [expect_add_distrib,Fintype.expect_const]
  refine add_le_add_left ?_ _
  refine le_trans (le_of_eq ?_) (adaptive b hrate K k z (fun U => prescribe k z (publicKeys U K))
    (fun U => monitor E sid (patched U k z K) k Y g {}) ρ
    (fun U t F => monitor_local E sid U k Y g Ref z K t F hq))
  refine expect_congr rfl fun U _ => ?_
  rw [mark_law]
  exact sum_congr rfl fun _ _ => mul_comm _ _

end Checkpoint
end QromOT.BatchOT.Grouped.Shape.Encoding
