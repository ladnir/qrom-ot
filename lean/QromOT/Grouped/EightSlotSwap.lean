import QromOT.Grouped.EightSlotViews

/-! # Exact resampling at the first packet and the delivered correction -/

noncomputable section
namespace QromOT.BatchOT.Grouped.Eight.Suite.Encoding.Transcript.LateSlots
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
variable {Sid W Ref : Type} [DecidableEq Sid] [Wires W] [Fintype Ref] [DecidableEq Ref]
    (sid : Sid) (E : S.Encoding Sid) (Y : E.CallerProgram W Bool) (ρ : Device W Ref)
    (g : GlobalState S Sid)
variable (T : S.Book) (U : Tags S) (V : Outputs S) (t : Split.Local S) (d : Odd S)

def outcome (x : Log S) : Option (S.KeysMsg × S.InputPairs × Correction S.n) :=
  match x.stage with
  | .finished k M u => some (k,M,u)
  | _ => none

theorem mono (x y : Log S) (h : Progress x y) : outcome x = none ∨ outcome x = outcome y := by
  rcases x with ⟨_|_|_,_⟩ <;> try exact .inl rfl
  right
  obtain ⟨hk,hl⟩ := h
  rcases y with ⟨_|_|_,_⟩ <;> simp [keyOf,lastOf,outcome] at hk hl ⊢
  exact ⟨hk,hl⟩

def run (r o a b' : Bool) :=
  score sid E Y ρ g (banks T U V t d r o a b') (branch T U V t d r o)

def tagPart (r : Bool) (j : Option S.KeysMsg) :=
  part sid E Y ρ g keyOf j (banks T U V t d r false true true) (branch T U V t d r false)

def outPart (o : Bool) (j : Option (S.KeysMsg × S.InputPairs × Correction S.n)) :=
  part sid E Y ρ g outcome j (banks T U V t d true o true true) (branch T U V t d true o)

theorem tag_swap (i : Option S.KeysMsg) :
    (𝔼 U, tagPart sid E Y ρ g T U V t d false i) =
    (𝔼 U, 𝔼 v, tagPart sid E Y ρ g T U V (noise t v) d true i) := by
  cases i with
  | none =>
    refine expect_congr rfl fun U _ => ?_
    rw [← expect_const (s := (univ : Finset (S.J → Bit))) univ_nonempty
      (tagPart sid E Y ρ g T U V t d false none)]
    refine expect_congr rfl fun v _ => ?_
    apply part_eq sid E Y ρ g keyOf (fun _ _ h => h.keys)
    · rintro ⟨_|_|_,_⟩ hx <;> first | rfl | simp [keyOf] at hx
    · rintro ⟨_|_|_,_⟩ hx <;> first | rfl | simp [keyOf] at hx
  | some k =>
    refine Eq.trans ((tagSlice T t k d).resample
      (fun U _ => tagPart sid E Y ρ g T U V t d false (some k))) ?_
    refine expect_congr rfl fun U _ => expect_congr rfl fun v _ => ?_
    let l := noise t v
    change tagPart sid E Y ρ g T (putTag T U l k d) V l d false (some k) =
      tagPart sid E Y ρ g T U V l d true (some k)
    apply part_eq sid E Y ρ g keyOf (fun _ _ h => h.keys)
    · rintro ⟨a,b⟩ hx
      cases a with
      | initial =>
        simp only [banks,keyOf,↓reduceIte,hide_tag]
      | replied k' _ | finished k' _ _ =>
        obtain rfl : k' = k := by simpa [keyOf] using hx
        rfl
    · rintro ⟨a,b⟩ hx
      cases a with
      | replied k' p =>
        obtain rfl : k' = k := by simpa [keyOf] using hx
        exact congrArg (fun v => some (Message.response v)) (replace_check T U V l d k')
      | _ => rfl

theorem output_swap (i : Option (S.KeysMsg × S.InputPairs × Correction S.n)) :
    (𝔼 V, outPart sid E Y ρ g T U V t d false i) =
    (𝔼 V, 𝔼 p, outPart sid E Y ρ g T U V (pads t p) d true i) := by
  cases i with
  | none =>
    refine expect_congr rfl fun V _ => ?_
    rw [← expect_const (s := (univ : Finset (Fin S.n → Msg))) univ_nonempty
      (outPart sid E Y ρ g T U V t d false none)]
    refine expect_congr rfl fun v _ => ?_
    apply part_eq sid E Y ρ g outcome mono
    · rintro ⟨_|_|_,_⟩ hx <;> first | rfl | simp [outcome] at hx
    · rintro ⟨_|_|_,_⟩ hx <;> first | rfl | simp [outcome] at hx
  | some i =>
    obtain ⟨k,M,u⟩ := i
    let e : Equiv.Perm (Fin S.n → Msg) := Equiv.addRight (fun j => M j (choice T t k u j + 1))
    refine Eq.trans ((outSlice T t k d u).resample
      (fun V _ => outPart sid E Y ρ g T U V t d false (some (k,M,u)))) ?_
    refine expect_congr rfl fun V _ => ?_
    symm
    refine Fintype.expect_equiv e _ _ fun p => ?_
    symm
    let l := pads t p
    change outPart sid E Y ρ g T U (putOut T V l k d M u) l d false (some (k,M,u)) =
      outPart sid E Y ρ g T U V l d true (some (k,M,u))
    apply part_eq sid E Y ρ g outcome mono
    · rintro ⟨a,b⟩ hx
      cases a with
      | finished k' M' u' =>
        obtain ⟨rfl,rfl,rfl⟩ : k' = k ∧ M' = M ∧ u' = u := by simpa [outcome] using hx
        rfl
      | _ => simp only [banks,↓reduceIte,hide_out]
    · rintro ⟨a,b⟩ hx
      cases a with
      | finished k' M' u' =>
        obtain ⟨rfl,rfl,rfl⟩ : k' = k ∧ M' = M ∧ u' = u := by simpa [outcome] using hx
        exact congrArg (fun v => some (Message.payload v)) (replace_output T U V l d k' M' u')
      | _ => rfl

theorem exact_swap :
    (𝔼 U, 𝔼 V, run sid E Y ρ g T U V t d false false true true) =
    (𝔼 U, 𝔼 V, 𝔼 w, 𝔼 p, run sid E Y ρ g T U V (pads (noise t w) p) d true true true true) := by
  have a (V : Outputs S) :
      (𝔼 U, run sid E Y ρ g T U V t d false false true true) =
      𝔼 U, 𝔼 w, run sid E Y ρ g T U V (noise t w) d true false true true := by
    simp only [run,score_sum sid E Y ρ g keyOf,expect_sum_comm]
    exact sum_congr rfl fun i _ => tag_swap sid E Y ρ g T V t d i
  have b (U : Tags S) (w : S.J → Bit) :
      (𝔼 V, run sid E Y ρ g T U V (noise t w) d true false true true) =
      𝔼 V, 𝔼 p, run sid E Y ρ g T U V (pads (noise t w) p) d true true true true := by
    simp only [run,score_sum sid E Y ρ g outcome,expect_sum_comm]
    exact sum_congr rfl fun i _ => output_swap sid E Y ρ g T U (noise t w) d i
  rw [expect_comm]
  simp_rw [a]
  rw [expect_comm]
  refine expect_congr rfl fun U _ => ?_
  rw [expect_comm]
  simp_rw [b]
  exact expect_comm ..

end QromOT.BatchOT.Grouped.Eight.Suite.Encoding.Transcript.LateSlots
