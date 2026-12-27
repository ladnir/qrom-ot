import QromOT.Grouped.EightSlotLift

/-! # Changing the mask difference in the receiver's actual interaction -/

noncomputable section
namespace QromOT.BatchOT.Grouped.Eight.Suite.Encoding.Transcript.MaskGame
open Cslib Cslib.Quantum Cslib.Crypto.Protocols.UC Cslib.Crypto.Protocols.UC.Quantum
open Cslib.Crypto.Protocols.UC.Quantum.ProgrammableRO (State)
open QromOT.BatchOT.Global.AuthenticatedAbsorb
open QromOT.BatchOT.Grouped.Eight.Ring Protocol
open Cslib.Probability.PMF Finset
open scoped BigOperators Classical
local notation "𝒰" => Cslib.Probability.PMF.uniformOfFintype
set_option synthInstance.maxSize 3000
set_option maxHeartbeats 1800000

variable {S : Suite}
open LateSlots
variable {Sid W Ref : Type} [DecidableEq Sid] [Wires W] [Fintype Ref] [DecidableEq Ref]
    (sid : Sid) (E : S.Encoding Sid) (Y : E.CallerProgram W Bool) (ρ : Device W Ref)
    (g : GlobalState S Sid)

abbrev Array8 (S : Suite) := S.G → Digit → Vector
abbrev Lookup (S : Suite) := (S.G × Index → Bit) → Bit → Seed
abbrev Obs (S : Suite) := Body S.G × Lookup S
abbrev Retain (S : Suite) := S.Book → S.KeysMsg → S.G → Digit

variable (pre T : S.Book) (t : Split.Local S) (k : S.KeysMsg)

def present (F : S.KeysMsg → Obs S) : Strategy S where
  first x :=
    let r := Split.preview T x t.h
    ((F x).1, fun j v => (table T).tag t.s.η r j v ((F x).2 ((table T).checks r j) v))
  last x M u := (t.s.ζ,fun j a => M j a + (table T).output t.s.ζ j (a + u.2 j)
    ((F x).2 (S.B u.1 j) (a + u.2 j)))

def books (F : S.KeysMsg → Obs S) := installed T t.h (fun x => (F x).1)

def play (F : S.KeysMsg → Obs S) :=
  score sid E Y ρ g (switch pre (books T t F)) (present T t F)

def contribution (F : S.KeysMsg → Obs S) (o : Option S.KeysMsg) :=
  part sid E Y ρ g keyOf o (switch pre (books T t F)) (present T t F)

theorem restrict {F F' : S.KeysMsg → Obs S} {o : Option S.KeysMsg}
    (h : ∀ x, some x = o → F x = F' x) :
    contribution sid E Y ρ g pre T t F o = contribution sid E Y ρ g pre T t F' o := by
  apply switch_eq
  intro x hx
  simp only [books,installed,present,h x hx,and_self]

def pack (m : Array8 S) (l : Lookup S) : Obs S :=
  ({raw T t.s k with masks := fun i a => m i a.val}, l)

def γ := (table T).tweak (Split.preview T k t.h)

def observe (sim : Bool) (z : Array8 S) :=
  pack T t k (MaskTranslation.masks id 0 z (if sim then γ T t k else t.s.difference))
    (MaskTranslation.slots S.π 0 z (t.s.difference + γ T t k))

def real (sim : Bool) := fun x => observe T t x sim (streams (table T) S.parity t.s x)

theorem original (sim : Bool) :
    play sid E Y ρ g T T t (real T t sim) =
      played sid E Y ρ g T t (if sim then translated else programmed) := by
  have zero (x : S.KeysMsg) :
      MaskTranslation.base 0 (streams (table T) S.parity t.s x) =
        base (table T) S.parity t.s x := by
    funext p
    exact zero_add _
  unfold play present real observe MaskTranslation.slots
  simp only [zero]
  cases sim <;> rfl

def randomize (b : Retain S) (sim : Bool) (v : Array8 S) := fun x =>
  let z := streams (table T) S.parity t.s x
  observe T t x sim (MaskTranslation.withRetained (b T x) (fun i => z i (b T x i)) v)

theorem exact_middle (b : Retain S) (odd : S.π t.s.difference = 1) :
    (𝔼 v, play sid E Y ρ g pre T t (randomize T t b false v)) =
    (𝔼 v, play sid E Y ρ g pre T t (randomize T t b true v)) := by
  simp only [play,score_sum sid E Y ρ g keyOf,expect_sum_comm]
  refine sum_congr rfl fun o _ => ?_
  cases o with
  | none =>
    refine expect_congr rfl fun v _ => ?_
    exact restrict sid E Y ρ g pre T t (o := none) (by simp)
  | some x =>
    have ho : S.π (t.s.difference + γ T t x) = 1 := by rw [map_add,odd,γ,even,add_zero]
    let e := MaskTranslation.translate (id : Digit → Digit) (b T x) (t.s.difference + γ T t x)
    refine Fintype.expect_equiv e _ _ fun v => ?_
    refine restrict sid E Y ρ g pre T t (o := some x)
      (F := randomize T t b false v) (F' := randomize T t b true (e v)) ?_
    intro y hy
    obtain rfl : y = x := Option.some.inj hy
    simp only [randomize,e,observe,MaskTranslation.translate_withRetained,
      MaskTranslation.translate_masks id (by rfl),MaskTranslation.translate_slots id (by rfl) _ _ _ _ ho,
      ↓reduceIte,Bool.false_eq_true]

end QromOT.BatchOT.Grouped.Eight.Suite.Encoding.Transcript.MaskGame
