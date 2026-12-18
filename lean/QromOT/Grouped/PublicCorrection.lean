import QromOT.Grouped.PublicLinear
/-! # Removing the adaptive receiver input from the third message -/
noncomputable section
namespace QromOT.BatchOT.Grouped.Shape.Encoding
open Cslib Cslib.Quantum Cslib.Crypto.Protocols.UC Cslib.Crypto.Protocols.UC.Quantum
open Cslib.Crypto.Protocols.UC.Quantum.ProgrammableRO (State)
open QromOT.BatchOTq
set_option synthInstance.maxSize 2400
set_option maxHeartbeats 340000
variable {P : Params} {S : Shape P}

namespace PublicRun
open Finset Cslib.Probability.PMF
open scoped Classical BigOperators
local notation "𝒰" => Cslib.Probability.PMF.uniformOfFintype

open Hidden (Odd Noise Masks)
open QromOT.BatchOT.Grouped.Shape.Encoding.Transcript (CoreSame avg_le)

def mode (fake : Bool) (F : Book S) := if fake then hidden F else F
def data (P : Params) (fake : Bool) : P.Pairs → P.Pairs := if fake then fun _ => 0 else id

def fixed (T : S.Table) (s : S.Sender) (k : S.First) (R : S.Response) (δ : P.L)
    (u : Correction P) (f : P.Pairs → P.Pairs) : Book S :=
  ⟨k,R,fun _ => u,fun _ m => send T s (f m) δ u⟩

variable {Sid W Ref : Type} [DecidableEq Sid] [Wires W] [Fintype Ref] [DecidableEq Ref]
    (sid : Sid) (E : S.Encoding Sid) (Y : E.CallerProgram W Bool) (ρ : Device W Ref)
    (B : Base S Sid)
variable {d : ℕ} (M : OutputSpec P d) (T : S.Table) (s : S.Sender) (k : S.First)
    (v : P.OutSeed) (R : S.Response) (δ : Odd P) (fake : Bool)

include M in
theorem remove_choice :
    (𝔼 b, value sid E Y ρ B T (mode fake (script T s k b v R δ.val))) =
      𝔼 b : S.G → S.A, value sid E Y ρ B T (fixed T s k R δ.val (v,linear v b) (data P fake)) := by
  let y := fun j : Inputs P => recover s (v,if fake then 0 else j.2.getD 0)
  refine exchange sid E Y ρ B T _ _ (fun j => shift M S v (y j)) fun j b => ?_
  have hu : (script T s k b v R δ.val).third (if fake then 0 else j.2.getD 0) =
      (v,linear v (shift M S v (y j) b)) := by
    rw [linear_shift,add_comm]
    refine Prod.ext rfl ?_
    funext i
    simp only [script,mix_eff_const,map_add,map_smul,δ.property,smul_eq_mul,mul_one,
      Pi.add_apply,y,recover,linear,add_assoc]
  cases fake <;> simp only [mode,hidden,data,Bool.false_eq_true,↓reduceIte] at *
  all_goals
    refine ⟨rfl,rfl,hu,?_⟩
    exact congrArg (send T s _ δ.val) hu

end PublicRun
end QromOT.BatchOT.Grouped.Shape.Encoding
