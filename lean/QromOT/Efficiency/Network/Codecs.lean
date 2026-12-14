import QromOT.Global.Receiver.Runtime

/-! # Structural codes of real OT packets and calls -/

namespace QromOT.BatchOT.Global.CertifiedNetworkCodecs

open Cslib.Crypto.Protocols.UC Cslib.Crypto.Protocols.UC.Quantum
open QromOT.BatchOT QromOT.BatchOTq ReceiverRuntime

variable (P : Params)

/-- The model supplies packet and first-message codecs. These three remaining
choices locate output symbols, fresh output seeds, and the check rows. -/
structure Fields where
  message : BitCode P.M
  outSeed : BitCode P.OutSeed
  checks : P.Check ≃ Fin (Fintype.card P.Check)

abbrev choice : BitCode P.Choice := zmod2Code.pi P.n
abbrev pairs (F : Fields P) : BitCode P.Pairs := (F.message.pi 2).pi P.n
abbrev output (F : Fields P) : BitCode P.Output := F.message.pi P.n

def flight4 (F : Fields P) : BitCode P.Flight4 :=
  (packetCode P).prod (((zmod2Code.pi 2).pi (Fintype.card P.Check)).transfer
    (Equiv.arrowCongr F.checks (Equiv.refl _)))

abbrev flight5 (F : Fields P) : BitCode P.Flight5 := F.outSeed.prod (choice P)
abbrev flight6 (F : Fields P) : BitCode P.Flight6 := P.outSaltCode.prod (pairs P F)

private def messageField : Fin 4 → Type := ![P.Flight1, P.Flight4, P.Flight5, P.Flight6]

private def messageEquiv : FS.Message P ≃ Σ i, messageField P i where
  toFun
    | .keys x => ⟨0,x⟩
    | .response x => ⟨1,x⟩
    | .correction x => ⟨2,x⟩
    | .payload x => ⟨3,x⟩
  invFun := fun ⟨i,x⟩ => Fin.cases
    (motive := fun i => messageField P i → FS.Message P)
    FS.Message.keys (Fin.cases FS.Message.response
      (Fin.cases FS.Message.correction (Fin.cases FS.Message.payload (fun i => nomatch i)))) i x
  left_inv := by intro x; cases x <;> rfl
  right_inv := by rintro ⟨i,x⟩; fin_cases i <;> rfl

def message (F : Fields P) : BitCode (FS.Message P) :=
  (BitCode.tagged (F := messageField P)
    (Fin.cases (flight1Code P) (Fin.cases (flight4 P F)
      (Fin.cases (flight5 P F) (Fin.cases (flight6 P F) (fun i => nomatch i)))))).transfer (messageEquiv P)

private def inputField : Fin 3 → Type := ![P.Pairs, P.Choice, Unit]

private def inputEquiv : BatchInput P ≃ Σ i, inputField P i where
  toFun
    | .send x => ⟨0,x⟩
    | .choose x => ⟨1,x⟩
    | .query => ⟨2,()⟩
  invFun := fun ⟨i,x⟩ => Fin.cases
    (motive := fun i => inputField P i → BatchInput P)
    BatchInput.send (Fin.cases BatchInput.choose (Fin.cases (fun _ => .query) (fun i => nomatch i))) i x
  left_inv := by intro x; cases x <;> rfl
  right_inv := by rintro ⟨i,x⟩; fin_cases i <;> rfl

def batchInput (F : Fields P) : BitCode (BatchInput P) :=
  (BitCode.tagged (F := inputField P)
    (Fin.cases (pairs P F) (Fin.cases (choice P) (Fin.cases BitCode.unit (fun i => nomatch i))))).transfer
    (inputEquiv P)

private def scheduleField : Fin 3 → Type := ![Fin 2, Fin 2 × FS.Message P, Fin 2]

private def scheduleEquiv : Schedule P ≃ Σ i, scheduleField P i where
  toFun
    | .deliver i => ⟨0,i⟩
    | .inject i x => ⟨1,(i,x)⟩
    | .read i => ⟨2,i⟩
  invFun := fun ⟨i,x⟩ => Fin.cases
    (motive := fun i => scheduleField P i → Schedule P)
    Schedule.deliver (Fin.cases (fun (i,x) => .inject i x)
      (Fin.cases Schedule.read (fun i => nomatch i))) i x
  left_inv := by intro x; cases x <;> rfl
  right_inv := by rintro ⟨i,x⟩; fin_cases i <;> rfl

abbrev partyIndex : BitCode (Fin 2) := BitCode.fin 2 1 (by decide)

def schedule (F : Fields P) : BitCode (Schedule P) :=
  (BitCode.tagged (F := scheduleField P) (Fin.cases partyIndex
    (Fin.cases (partyIndex.prod (message P F)) (Fin.cases partyIndex (fun i => nomatch i))))).transfer
    (scheduleEquiv P)

private def optionField (X : Type) (i : Fin 2) : Type := ![Unit, X] i

private def optionEquiv (X : Type) : Option X ≃ Σ i, optionField X i where
  toFun
    | none => ⟨0,()⟩
    | some x => ⟨1,x⟩
  invFun := fun ⟨i,x⟩ => Fin.cases
    (motive := fun i => optionField X i → Option X) (fun _ => none) (Fin.cases some (fun i => nomatch i)) i x
  left_inv := by intro x; cases x <;> rfl
  right_inv := by rintro ⟨i,x⟩; fin_cases i <;> rfl

def option {X : Type} (c : BitCode X) : BitCode (Option X) :=
  (BitCode.tagged (F := optionField X) (Fin.cases BitCode.unit (Fin.cases c (fun i => nomatch i)))).transfer
    (optionEquiv X)

private def outputEquiv (X : Type) : OTOutput X ≃ Option X where
  toFun | .aborted => none | .delivered x => some x
  invFun | none => .aborted | some x => .delivered x
  left_inv := by intro x; cases x <;> rfl
  right_inv := by intro x; cases x <;> rfl

def partyRequest (F : Fields P) : BitCode (Fin 2 × BatchInput P) := partyIndex.prod (batchInput P F)
def partyReply (F : Fields P) : BitCode (Option (OTOutput P.Output)) :=
  option ((option (output P F)).transfer (outputEquiv _))

def realReply (F : Fields P) : BitCode (Option (FS.Message P)) := option (message P F)

theorem option_width {X : Type} (c : BitCode X) : (option c).width = 1 + c.width := by
  simp only [option, BitCode.transfer_width, BitCode.taggedBy_width]
  change 1 + (Finset.univ.sup fun i : Fin 2 =>
    (Fin.cases (motive := fun i => BitCode (optionField X i)) BitCode.unit
      (Fin.cases c (fun j => nomatch j)) i).width) = _
  congr 1
  apply Nat.le_antisymm
  · apply Finset.sup_le
    intro i _
    fin_cases i
    · exact Nat.zero_le _
    · exact Nat.le_refl _
  · exact Finset.le_sup (f := fun i : Fin 2 =>
      (Fin.cases (motive := fun i => BitCode (optionField X i)) BitCode.unit
        (Fin.cases c (fun j => nomatch j)) i).width) (Finset.mem_univ 1)

theorem partyReply_width (F : Fields P) :
    (partyReply P F).width = 2 + P.n * F.message.width := by
  simp only [partyReply, option_width, BitCode.transfer_width, output, BitCode.pi_width]
  omega

def flightWidths (F : Fields P) : ℕ :=
  (flight1Code P).width + (flight4 P F).width + (flight5 P F).width + (flight6 P F).width

theorem message_width_le (F : Fields P) : (message P F).width ≤ 2 + flightWidths P F := by
  simp only [message, BitCode.transfer_width, BitCode.taggedBy_width, BitCode.supWidth,
    Equiv.refl_symm, Equiv.refl_apply, flightWidths]
  change 2 + _ ≤ 2 + _
  apply Nat.add_le_add_left
  apply Finset.sup_le
  intro i _
  fin_cases i
  · change (flight1Code P).width ≤ _
    omega
  · change (flight4 P F).width ≤ _
    omega
  · change (flight5 P F).width ≤ _
    omega
  · change (flight6 P F).width ≤ _
    omega

theorem realReply_width_le (F : Fields P) : (realReply P F).width ≤ 3 + flightWidths P F := by
  rw [realReply, option_width]
  have := message_width_le P F
  omega

end QromOT.BatchOT.Global.CertifiedNetworkCodecs
