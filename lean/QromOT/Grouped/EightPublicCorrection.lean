import QromOT.Grouped.EightPublicClock
import QromOT.Grouped.EightPublicLinear
/-! # Adaptive inputs in public transcripts

Only the first accepted inputs affect the transcript. We partition at
termination and reindex the remaining coins separately on each summand.
-/
noncomputable section
namespace QromOT.BatchOT.Grouped.Eight.Suite.Encoding
open Cslib Cslib.Quantum Cslib.Crypto.Protocols.UC Cslib.Crypto.Protocols.UC.Quantum
open Cslib.Crypto.Protocols.UC.Quantum.ProgrammableRO (State)
open Protocol QromOT.BatchOTq QromOT.BatchOT.Grouped.Eight.Ring
set_option synthInstance.maxSize 3000
set_option maxHeartbeats 1500000
variable {S : Suite}

namespace PublicRun
open Honest
open Finset Cslib.Probability.PMF
open scoped Classical BigOperators
local notation "𝒰" => Cslib.Probability.PMF.uniformOfFintype


open Transcript.LateSlots (Odd)
variable {Sid W Ref : Type} [DecidableEq Sid] [Wires W] [Fintype Ref] [DecidableEq Ref]
    (sid : Sid) (E : S.Encoding Sid) (Y : E.CallerProgram W Bool) (ρ : Device W Ref)
    (B : Base S Sid) (T : S.Book) (s : S.TapeS) (k : S.KeysMsg) (r : Rows S.G)
    (v : Bits S.n) (R : S.ReplyMsg) (δ : Seed) (fake : Bool)

def mode (fake : Bool) (F : Script S) := if fake then hidden F else F
def data (S : Suite) (fake : Bool) : S.InputPairs → S.InputPairs := if fake then fun _ => 0 else id

def fixed (u : Correction S.n) (f : S.InputPairs → S.InputPairs) : Script S :=
  ⟨k,R,fun _ => u,fun _ m => payloadAt T s (r,δ) (f m) u⟩

def adaptive (b : S.G → Digit) : Script S :=
  let x := eff r (fun _ => δ) (Function.uncurry b)
  let u := fun σ : Bits S.n => (v,fun j => σ j + S.π (mix (S.B v j) x))
  ⟨k,R,u,fun σ m => payloadAt T s (r,δ) m (u σ)⟩

variable {d : ℕ} (M : SenderGame.OutputSpec S d)

include M in
theorem remove_choice (ho : S.π δ = 1) :
    (𝔼 b, value sid E Y ρ B T (mode fake (adaptive T s k r v R δ b))) =
      𝔼 b, value sid E Y ρ B T (fixed T s k r R δ (v,linear S v b) (data S fake)) := by
  let y := fun j : Inputs S => Split.recover (S := S) r (v,if fake then 0 else j.2.getD 0)
  refine exchange sid E Y ρ B T _ _ (fun j => shift M v (y j)) fun j b => ?_
  have hu : (adaptive T s k r v R δ b).third (if fake then 0 else j.2.getD 0) =
      (v,linear S v (shift M v (y j) b)) := by
    rw [linear_shift,add_comm]
    refine Prod.ext rfl ?_
    funext i
    simp only [adaptive,mix_eff_const,map_add,map_smul,ho,smul_eq_mul,mul_one,
      Pi.add_apply,y,Split.recover,linear,add_assoc]
  cases fake <;> simp only [mode,Honest.hidden,data,Bool.false_eq_true,↓reduceIte] at *
  all_goals
    refine ⟨rfl,rfl,hu,?_⟩
    exact congrArg (payloadAt T s (r,δ) _) hu

theorem delivered (ok : E.allowed sid ∅ Y) (F : Script S) :
    Honest.observe (E.kernel (delivery F) W Ref) Y ((.start none none,fresh sid B T),ρ) =
      showBook sid E Y ρ B T F := by
  have D : Implements sid ∅ (delivery F) (fun _ => T) (act F)
      (fun x m => m.1 = x ∧ localTable sid m.2 = T) := by
    constructor
    · exact fun _ _ h => h.2
    · rintro i x ⟨y,g⟩ ⟨h,hg⟩
      change y = x at h
      subst y
      refine ⟨((act F i x).2,g),?_,⟨rfl,hg⟩,ForeignEq.refl _ _⟩
      rcases i with ⟨_,_⟩|⟨_,_⟩|q <;> rfl
    · exact fun c w _ m h ha => ⟨⟨h.1,(preserved sid m.2 ∅ c ha w).trans h.2⟩,rfl⟩
  exact D.law E Y ok (.start none none) (_,fresh sid B T) ⟨rfl,local_fresh ..⟩
    (Checkpoint.ambient sid B) (foreign_fresh sid B T _) ρ

end PublicRun
end QromOT.BatchOT.Grouped.Eight.Suite.Encoding
