import QromOT.Grouped.EightPublicDetach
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


open Transcript.LateSlots (Odd Tags Outputs overlay)

open QromOT.BatchOT.Grouped.Eight.Suite.Encoding.Transcript (avg_le)
variable {Sid W Ref : Type} [DecidableEq Sid] [Wires W] [Fintype Ref] [DecidableEq Ref]
    (sid : Sid) (E : S.Encoding Sid) (Y : E.CallerProgram W Bool) (ρ : Device W Ref)
    (B : Base S Sid)
open Transcript.MaskGame.Stop
open QromOT.BatchOT.Grouped.Eight.Ring
variable (T : S.Book) (s : S.TapeS) (k : S.KeysMsg)
    (u : Correction S.n) (f : S.InputPairs → S.InputPairs)

variable (x : Public S) (v : Pads S) (a : Odd S)
def packetOf (x : Public S) (v : Pads S) : Body S.G :=
  ⟨s.ξ,s.η,fun i => (x.2 i).1,fun i => (x.2 i).2,fun i j => v (i,j.val)⟩

def flatten (S : Suite) : Pads S ≃ (S.G → Digit → Eight.Vector) :=
  ⟨Function.curry,Function.uncurry,fun _ => rfl,fun _ => rfl⟩

def toMasks (a : Odd S) : Equiv.Perm (Pads S) :=
  ((flatten S).trans (MaskTranslation.honestEquiv id 0 a.val)).trans (flatten S).symm

theorem packet_eq :
    packetOf s x (toMasks a v) = bareBody {s with difference := a.val} x v := by
  unfold packetOf bareBody
  congr 1
  funext i j
  change MaskTranslation.baseAndMasks id 0 a.val (Function.curry v) i j.val = _
  rw [MaskTranslation.baseAndMasks,ite_eq_right j.property]

theorem base_eq : bareRows S (toMasks a v) = bareRows S v := by
  funext i
  change MaskTranslation.baseAndMasks id 0 a.val (Function.curry v) i.1 0 i.2 = _
  simp [MaskTranslation.baseAndMasks,MaskTranslation.base,bareRows]

def modify (S : Suite) (v : Pads S) (r : Rows S.G) : Pads S := fun j =>
  if j.2 = 0 then fun l => r (j.1,l) else v j

theorem cross (F : Body S.G → Rows S.G → ℝ) :
    (𝔼 v, F (packetOf s x v) (bareRows S v)) = 𝔼 v, 𝔼 r, F (packetOf s x v) r := by
  let A := fun y : Pads S × Rows S.G => (modify S y.1 y.2,bareRows S y.1)
  have h : Function.Involutive A := by
    rintro ⟨v,r⟩
    apply Prod.ext
    · funext j l
      by_cases e : j.2 = 0
      · obtain ⟨i,j⟩ := j
        change j = 0 at e
        subst j
        simp [A,modify,bareRows]
      · simp [A,modify,e]
    · funext i
      simp [A,modify,bareRows]
  have eq := Fintype.expect_equiv h.toPerm
    (fun y => F (packetOf s x y.1) (bareRows S y.1)) (fun y => F (packetOf s x y.1) y.2)
    (fun y => by
      have e : packetOf s x (modify S y.1 y.2) = packetOf s x y.1 := by
        simp [packetOf,modify]
        funext i j
        rw [ite_eq_right j.property]
      exact congrArg (fun l => F l (bareRows S y.1)) e.symm)
  simpa only [expect_prod,expect_const univ_nonempty] using eq

def oddPerm (L : Body S.G) : Equiv.Perm (Odd S) :=
  (show Function.Involutive (fun a => delta T k a L) by
    intro a
    apply Subtype.ext
    simp [delta,add_assoc,add_self_eq_zero_of_zmod2]).toPerm

theorem clean :
    (𝔼 a, 𝔼 v, value sid E Y ρ B T (story T s k u f a x v)) =
     𝔼 v, 𝔼 r, 𝔼 a, value sid E Y ρ B T (visible T s k r (packetOf s x v) u f a) := by
  let F := fun (a : Odd S) (L : Body S.G) (r : Rows S.G) =>
    value sid E Y ρ B T (visible T s k r L u f (delta T k a L))
  refine Eq.trans (b := 𝔼 a, 𝔼 v, 𝔼 r, F a (packetOf s x v) r) ?_ ?_
  · refine expect_congr rfl fun a _ => ?_
    rw [← cross s x (F a)]
    refine Fintype.expect_equiv (toMasks a) _ _ fun v => ?_
    rw [packet_eq,base_eq]
    rfl
  rw [expect_comm]
  refine expect_congr rfl fun v _ => ?_
  rw [expect_comm]
  exact expect_congr rfl fun r _ => Fintype.expect_equiv (oddPerm T k (packetOf s x v)) _ _ fun _ => rfl

end PublicRun
end QromOT.BatchOT.Grouped.Eight.Suite.Encoding
