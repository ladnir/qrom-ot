module

/-!
# Split-echo extraction for one corrupt receiver

After sending the simulated proof, the sender simulator remembers its two
challenges. An echo matching exactly one challenge fixes the ideal choice.
The ideal answer supplies the corresponding plaintext for payload encryption.
The other plaintext is zero. The caller provides the zero value and encrypts
both plaintexts with fresh coins. The controller has no access to the other
sender input.
-/

public section

namespace EchoOT.SplitEcho

variable {C : Type u} {M : Type v}

def select {X : Type u} (b : Bool) (left right : X) : X :=
  if b then right else left

/-- Equal challenges, including an echo equal to both, give no choice. -/
def extract [DecidableEq C] (r₀ r₁ echo : C) : Option Bool :=
  if r₀ = r₁ then none
  else if echo = r₀ then some false
  else if echo = r₁ then some true
  else none

theorem extract_eq_some_iff [DecidableEq C] (r₀ r₁ echo : C) (b : Bool) :
    extract r₀ r₁ echo = some b ↔
      echo = select b r₀ r₁ ∧ echo ≠ select (!b) r₀ r₁ := by
  cases b <;> by_cases ht : r₀ = r₁ <;> by_cases hl : echo = r₀ <;>
    by_cases hr : echo = r₁ <;> simp_all [extract, select]

/-- Off the tie and hidden-echo events, the simulator requests the visible
branch exactly when the common-challenge sender would accept its echo. -/
theorem extract_off_hidden_echo [DecidableEq C] (r₀ r₁ echo : C) (visible : Bool)
    (distinct : r₀ ≠ r₁) (miss : echo ≠ select (!visible) r₀ r₁) :
    extract r₀ r₁ echo =
      (if echo = select visible r₀ r₁ then some visible else none) := by
  cases visible <;> simp_all [extract, select]

inductive State (C : Type u) where
  | awaitingEcho (r₀ r₁ : C)
  | awaitingIdeal (choice : Bool)
  | closed
  deriving DecidableEq, Repr

inductive Event (C : Type u) (M : Type v) where
  | echo (value : C)
  | malformed
  | quit
  /-- Private reply to an outstanding ideal choice. -/
  | idealReply (value : M)
  deriving DecidableEq, Repr

inductive Action (M : Type v) where
  | idle
  | abort
  | request (choice : Bool)
  /-- Private command to the sender's two-branch encryption routine. -/
  | encryptPayloads (left right : M)
  deriving DecidableEq, Repr

@[expose] def payloads (b : Bool) (zero value : M) : M × M :=
  if b then (zero, value) else (value, zero)

@[expose] def step [DecidableEq C] (zero : M) (s : State C) (e : Event C M) : Action M × State C :=
  match s, e with
  | .closed, _ => (.idle, .closed)
  | .awaitingEcho r₀ r₁, .echo x =>
    match extract r₀ r₁ x with
    | some b => (.request b, .awaitingIdeal b)
    | none => (.abort, .closed)
  | .awaitingEcho _ _, .idealReply _ => (.idle, s)
  | .awaitingIdeal b, .idealReply value =>
    let (left, right) := payloads b zero value
    (.encryptPayloads left right, .closed)
  | .awaitingIdeal _, .echo _ | _, .malformed | _, .quit => (.abort, .closed)

theorem request_left [DecidableEq C] (zero : M) (r₀ r₁ : C) (h : r₀ ≠ r₁) :
    step zero (.awaitingEcho r₀ r₁) (.echo r₀) = (.request false, .awaitingIdeal false) := by
  simp [step, extract, h]

theorem request_right [DecidableEq C] (zero : M) (r₀ r₁ : C) (h : r₀ ≠ r₁) :
    step zero (.awaitingEcho r₀ r₁) (.echo r₁) = (.request true, .awaitingIdeal true) := by
  simp [step, extract, h, Ne.symm h]

theorem tie_aborts [DecidableEq C] (zero : M) (r x : C) :
    step zero (.awaitingEcho r r) (.echo x) = (.abort, .closed) := by
  simp [step, extract]

theorem invalid_echo_aborts [DecidableEq C] (zero : M) (r₀ r₁ x : C)
    (hl : x ≠ r₀) (hr : x ≠ r₁) :
    step zero (.awaitingEcho r₀ r₁) (.echo x) = (.abort, .closed) := by
  by_cases ht : r₀ = r₁ <;> simp [step, extract, ht, hl, hr]

theorem early_ideal_reply [DecidableEq C] (zero value : M) (r₀ r₁ : C) :
    step zero (.awaitingEcho r₀ r₁) (.idealReply value) = (.idle, .awaitingEcho r₀ r₁) := by
  simp [step]

theorem duplicate_echo [DecidableEq C] (zero : M) (b : Bool) (x : C) :
    step zero (.awaitingIdeal b) (.echo x) = (.abort, .closed) := by simp [step]

theorem terminal [DecidableEq C] (zero : M) (e : Event C M) :
    step zero .closed e = (.idle, .closed) := by simp [step]

theorem encryptPayloads_iff [DecidableEq C] (zero left right : M) (s : State C)
    (e : Event C M) :
    (step zero s e).1 = .encryptPayloads left right ↔
      ∃ b value, s = .awaitingIdeal b ∧ e = .idealReply value ∧
        payloads b zero value = (left, right) := by
  cases s with
  | closed => simp [step]
  | awaitingEcho r₀ r₁ =>
    cases e with
    | echo x => cases h : extract r₀ r₁ x <;> simp [step, h]
    | _ => simp [step]
  | awaitingIdeal b =>
    cases e <;> cases b <;> simp [step, payloads]

private def choiceBudget : State C → Nat
  | .awaitingEcho _ _ => 1
  | _ => 0

private def choiceCost : Action M → Nat
  | .request _ => 1
  | _ => 0

private theorem choiceBudget_step [DecidableEq C] (zero : M) (s : State C) (e : Event C M) :
    choiceCost (step zero s e).1 + choiceBudget (step zero s e).2 ≤ choiceBudget s := by
  cases s with
  | closed => simp [step, choiceCost, choiceBudget]
  | awaitingEcho r₀ r₁ =>
    cases e with
    | echo x => cases h : extract r₀ r₁ x <;> simp [step, h, choiceCost, choiceBudget]
    | _ => simp [step, choiceCost, choiceBudget]
  | awaitingIdeal b => cases e <;> cases b <;> simp [step, payloads, choiceCost, choiceBudget]

/-- Number of ideal choices issued on an arbitrary finite activation trace. -/
def countRequests [DecidableEq C] (zero : M) (s : State C) : List (Event C M) → Nat
  | [] => 0
  | e :: rest => choiceCost (step zero s e).1 + countRequests zero (step zero s e).2 rest

private theorem countRequests_le_budget [DecidableEq C] (zero : M) (s : State C)
    (events : List (Event C M)) : countRequests zero s events ≤ choiceBudget s := by
  induction events generalizing s with
  | nil => exact Nat.zero_le _
  | cons e rest ih =>
    exact Nat.le_trans (Nat.add_le_add_left (ih (step zero s e).2) _) (choiceBudget_step zero s e)

theorem requests_at_most_once [DecidableEq C] (zero : M) (r₀ r₁ : C)
    (events : List (Event C M)) : countRequests zero (.awaitingEcho r₀ r₁) events ≤ 1 :=
  countRequests_le_budget zero (.awaitingEcho r₀ r₁) events

/-- Correctness on the selected public key suffices to recover the ideal
message for every pair of encryption coins. The other key is unrestricted. -/
theorem decrypt_selected {Cipher : Type w} {Coins : Type z} (b : Bool) (zero value : M)
    (enc : Bool → M → Coins → Cipher) (dec : Cipher → M) (coins₀ coins₁ : Coins)
    (correct : ∀ m ρ, dec (enc b m ρ) = m) :
    let (m₀, m₁) := payloads b zero value
    dec (select b (enc false m₀ coins₀) (enc true m₁ coins₁)) = value := by
  cases b <;> simp [payloads, select, correct]

end EchoOT.SplitEcho
