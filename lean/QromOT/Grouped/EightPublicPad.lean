import QromOT.Grouped.EightPublicUniform
import QromOT.Grouped.EightPadDraw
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

abbrev Info := Head × (Digit → Hint)
abbrev Public (S : Suite) := Shifts × (S.G → Info)
abbrev Pads (S : Suite) := S.G × Digit → Eight.Vector
abbrev Tables (S : Suite) := S.G × Digit → Seed → Eight.Vector

def sample (d : Shifts) (i : S.G) (c : Coins) : Info × (Digit → Seed) :=
  let raw := jointDraw T k d i c
  let split := fun a => splitTail S.parity (raw.2 a)
  ((raw.1,fun a => (split a).1),fun a => (split a).2)

def bareBody (x : Public S) (v : Pads S) : Body S.G :=
  ⟨s.ξ,s.η,fun i => (x.2 i).1,fun i => (x.2 i).2,fun i a =>
    MaskTranslation.masks id 0 (Function.curry v) s.difference i a.val⟩

def bareRows (S : Suite) (v : Pads S) : Rows S.G := fun i => v (i.1,0) i.2

variable (a : Odd S)

def delta (L : Body S.G) : Odd S :=
  ⟨a.val + (table T).tweak (rho (table T) k L),by simp [even,a.property]⟩

def story (x : Public S) (v : Pads S) :=
  let L := bareBody {s with difference := a.val} x v
  visible T s k (bareRows S v) L u f (delta T k a L)

def routed (x : Public S) (v : Pads S) :=
  route E (remaining E sid (inject s.ξ T (x.1,0))) (act (story T s k u f a x v))
    Y (.start none none) (Checkpoint.ambient sid B)

def withPads (d : Shifts) (t : Tables S) := inject s.ξ T (d,Function.curry t)

theorem answers (d : Shifts) (t : Tables S) (g : GlobalState S Sid) :
    PadSwap.answer (dec E sid s.ξ) (enc E s.ξ) t
      (remaining E sid (inject s.ξ T (d,0)) g) =
    remaining E sid (withPads T s d t) g := by
  let L : Body S.G := ⟨s.ξ,s.η,0,0,0⟩
  have h := full_answer E sid s.ξ T L (T ⟨.bind,L⟩) (d,Function.curry t) g
  have hh (z : Bank S.G) :
      Split.install (inject s.ξ T (d,z)) L (T ⟨.bind,L⟩) = inject s.ξ T (d,z) :=
    Function.update_eq_self ..
  dsimp only at h
  rw [hh,hh] at h
  exact h

theorem routed_eq (x : Public S) (v : Pads S) (t : Tables S) :
    (PadSwap.run (dec E sid s.ξ) (enc E s.ξ) (relabelState (Equiv.sumEmpty W Empty).symm ρ)
       t (routed sid E Y B T s k u f a x v) true).toReal =
    value sid E Y ρ B (withPads T s x.1 t) (story T s k u f a x v) :=
  route_score E sid _ (act _) _ _ _ _ (answers sid E T s x.1 t) ρ Y _ _

def law (d : Shifts) (i : S.G) := coins.map (sample T k d i)

def charge := ∑ i : S.G, ∑ j : Digit, average (𝒰 Shifts)
    (fun d => GroupLaw.error (law T k d i) j)

end PublicRun
end QromOT.BatchOT.Grouped.Eight.Suite.Encoding
