import QromOT.Grouped.Certified.Codes.WireFields

/-! # W2b: codes for the four-way real network (`Message`, `Schedule`, `Option Message`)

The tag orders are: message `keys, response, correction, payload`; schedule
`read, deliver, inject`. The schedule tag `read` is `0`, so the default request
`.read 0` is the all-zero word, and the default reply `none` is all zeros as well.
-/
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1600000
set_option synthInstance.maxSize 4096
namespace QromOT.BatchOT.Grouped.Lattice.FourWay.Wire
open Cslib Cslib.Crypto.Protocols.UC Cslib.Crypto.Protocols.UC.Quantum
open Turing.MultiTapeTM ComputableInPolyTime
open QromOT.BatchOTq QromOT.BatchOT.Grouped.Shape
open FS.Growing
open QromOT.BatchOT.Global
open CertifiedNetworkCodecs CertifiedNetworkPorts CertifiedPartyUniform

/-! ## Messages -/

/-- Payload types of the four message constructors. -/
def MessageField (k : ℕ) : Fin 4 → Type :=
  ![(shape k).First, (shape k).Response, Correction (batch k), Payload (batch k)]

def messageEquiv (k : ℕ) : (shape k).Message ≃ Σ i, MessageField k i where
  toFun
    | .keys x => ⟨0, x⟩
    | .response x => ⟨1, x⟩
    | .correction x => ⟨2, x⟩
    | .payload x => ⟨3, x⟩
  invFun := fun ⟨i, x⟩ => Fin.cases
    (motive := fun i => MessageField k i → (shape k).Message)
    Message.keys (Fin.cases Message.response
      (Fin.cases Message.correction (Fin.cases Message.payload (fun i => nomatch i)))) i x
  left_inv := by intro x; cases x <;> rfl
  right_inv := by rintro ⟨i, x⟩; fin_cases i <;> rfl

/-- Field codes of the message constructors. -/
def messageFields (k : ℕ) : (i : Fin 4) → BitCode (MessageField k i) :=
  Fin.cases (first k) (Fin.cases (response k)
    (Fin.cases (flight5 (batch k) (fields k)) (Fin.cases (flight6 (batch k) (fields k))
      (fun i => nomatch i))))

/-- A tagged four-way network message. -/
def message (k : ℕ) : BitCode (shape k).Message :=
  (BitCode.tagged (messageFields k)).transfer (messageEquiv k)

theorem width_messageFields (i : Fin 4) : HasWidth (fun k => messageFields k i) := by
  fin_cases i
  · exact width_first
  · exact width_response
  · exact width_flight5
  · exact width_flight6

theorem valid_messageFields (i : Fin 4) : HasValidation (fun k => messageFields k i) := by
  fin_cases i
  · exact valid_first
  · exact valid_response
  · exact valid_flight5
  · exact valid_flight6

theorem width_message : HasWidth message :=
  width_tagged (A := messageFields) width_messageFields

theorem valid_message : HasValidation message :=
  valid_transfer (fun k => BitCode.tagged (messageFields k)) messageEquiv
    (valid_tagged (A := messageFields) valid_messageFields width_messageFields)

/-- Total payload width of the four constructors. -/
def messageWidths (k : ℕ) : ℕ :=
  (first k).width + (response k).width + (flight5 (batch k) (fields k)).width +
    (flight6 (batch k) (fields k)).width

theorem message_width_le (k : ℕ) : (message k).width ≤ 2 + messageWidths k := by
  change BitCode.tagWidth 4 + maxWidth (fun k => messageFields k) k ≤ _
  have ht : BitCode.tagWidth 4 = 2 := by decide
  rw [ht]
  apply Nat.add_le_add_left
  apply BitCode.supWidth_le
  intro i
  fin_cases i
  · change (first k).width ≤ _; unfold messageWidths; omega
  · change (response k).width ≤ _; unfold messageWidths; omega
  · change (flight5 (batch k) (fields k)).width ≤ _; unfold messageWidths; omega
  · change (flight6 (batch k) (fields k)).width ≤ _; unfold messageWidths; omega

theorem width_messageWidths : ComputableInPolyTime messageWidths encUnary encUnary :=
  unary_add' (unary_add' (unary_add' width_first width_response) width_flight5) width_flight6

/-! ## Schedules -/

/-- Payload types of `read`, `deliver` and `inject`. -/
def ScheduleField (k : ℕ) : Fin 3 → Type := ![Fin 2, Fin 2, Fin 2 × (shape k).Message]

def scheduleEquiv (k : ℕ) : (shape k).Schedule ≃ Σ i, ScheduleField k i where
  toFun
    | .read i => ⟨0, i⟩
    | .deliver i => ⟨1, i⟩
    | .inject i x => ⟨2, (i, x)⟩
  invFun := fun ⟨i, x⟩ => Fin.cases
    (motive := fun i => ScheduleField k i → (shape k).Schedule)
    Schedule.read (Fin.cases Schedule.deliver
      (Fin.cases (fun (i, x) => .inject i x) (fun i => nomatch i))) i x
  left_inv := by intro x; cases x <;> rfl
  right_inv := by rintro ⟨i, x⟩; fin_cases i <;> rfl

def scheduleFields (k : ℕ) : (i : Fin 3) → BitCode (ScheduleField k i) :=
  Fin.cases partyIndex (Fin.cases partyIndex
    (Fin.cases (partyIndex.prod (message k)) (fun i => nomatch i)))

/-- A tagged network request of the four-way real protocol. -/
def schedule (k : ℕ) : BitCode (shape k).Schedule :=
  (BitCode.tagged (scheduleFields k)).transfer (scheduleEquiv k)

theorem width_scheduleFields (i : Fin 3) : HasWidth (fun k => scheduleFields k i) := by
  fin_cases i
  · exact const 1
  · exact const 1
  · exact width_prod (const 1) width_message

theorem valid_scheduleFields (i : Fin 3) : HasValidation (fun k => scheduleFields k i) := by
  fin_cases i
  · exact valid_const partyIndex
  · exact valid_const partyIndex
  · exact valid_prod (valid_const partyIndex) valid_message (const 1)

theorem width_schedule : HasWidth schedule :=
  width_tagged (A := scheduleFields) width_scheduleFields

theorem valid_schedule : HasValidation schedule :=
  valid_transfer (fun k => BitCode.tagged (scheduleFields k)) scheduleEquiv
    (valid_tagged (A := scheduleFields) valid_scheduleFields width_scheduleFields)

theorem schedule_width (k : ℕ) : (schedule k).width = 2 + (1 + (message k).width) := by
  change BitCode.tagWidth 3 + maxWidth (fun k => scheduleFields k) k = _
  have ht : BitCode.tagWidth 3 = 2 := by decide
  rw [ht]
  apply congrArg (fun x => 2 + x)
  apply Nat.le_antisymm
  · apply BitCode.supWidth_le
    intro i
    fin_cases i
    · change 1 ≤ _; omega
    · change 1 ≤ _; omega
    · exact le_refl _
  · exact BitCode.le_supWidth (Equiv.refl (Fin 3)) (scheduleFields k) 2

/-- The default request `.read 0` is the all-zero word. -/
theorem word_transfer {X Y : Type} (c : BitCode X) (e : Y ≃ X) (y : Y) :
    word (c.transfer e) y = word c (e y) := rfl

theorem schedule_default (k : ℕ) :
    word (schedule k) (.read 0) = List.replicate (schedule k).width false := by
  have hm : maxWidth (fun k => scheduleFields k) k = 1 + (message k).width := by
    have h := schedule_width k
    change BitCode.tagWidth 3 + maxWidth (fun k => scheduleFields k) k = _ at h
    have ht : BitCode.tagWidth 3 = 2 := by decide
    omega
  have he : scheduleEquiv k (.read 0) = ⟨(0 : Fin 3), (0 : Fin 2)⟩ := rfl
  have ht : tagWord (0 : Fin 3) = List.replicate 2 false := by decide
  have hz : word (scheduleFields k 0) (0 : Fin 2) = [false] := by
    change word partyIndex 0 = [false]
    decide
  have h0 : (scheduleFields k 0).width = 1 := rfl
  rw [schedule_width, schedule, word_transfer, he,
    word_tagged (A := fun k => scheduleFields k) k 0 (0 : Fin 2), ht, hz, hm, h0,
    Nat.add_sub_cancel_left, List.replicate_add, List.replicate_add]
  simp

/-- The all-zero word of a uniformly computable width. -/
theorem zeros_ppt {X : ℕ → Type} {c : ∀ k, BitCode (X k)} (h : HasWidth c) :
    ComputableInPolyTime (fun k => List.replicate (c k).width false) encUnary encBits :=
  (bitsReplicate false).comp h

theorem default_schedule_ppt :
    ComputableInPolyTime (fun k => word (schedule k) (.read 0)) encUnary encBits := by
  have h : (fun k => word (schedule k) (.read 0)) =
      fun k => List.replicate (schedule k).width false := funext schedule_default
  rw [h]
  exact zeros_ppt width_schedule

/-! ## Network replies -/

/-- `Option Message` with a one-bit presence tag. -/
def realReply (k : ℕ) : BitCode (Option (shape k).Message) := option (message k)

theorem width_realReply : HasWidth realReply := width_option width_message

theorem valid_realReply : HasValidation realReply := valid_option valid_message width_message

theorem realReply_width (k : ℕ) : (realReply k).width = 1 + (message k).width :=
  option_width _

theorem realReply_default (k : ℕ) :
    word (realReply k) none = List.replicate (realReply k).width false := by
  rw [realReply_width]
  exact option_none_word _

theorem default_realReply_ppt :
    ComputableInPolyTime (fun k => word (realReply k) none) encUnary encBits := by
  have h : (fun k => word (realReply k) none) =
      fun k => List.replicate (realReply k).width false := funext realReply_default
  rw [h]
  exact zeros_ppt width_realReply

theorem realReply_width_le (k : ℕ) : (realReply k).width ≤ 3 + messageWidths k := by
  rw [realReply_width]
  have := message_width_le k
  omega

end QromOT.BatchOT.Grouped.Lattice.FourWay.Wire
