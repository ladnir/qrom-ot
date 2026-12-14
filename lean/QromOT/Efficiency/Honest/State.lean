import QromOT.Efficiency.Execution.Real
import QromOT.Efficiency.Network.Widths

/-! # Fixed-width state for the lowered authenticated real machine -/

noncomputable section
set_option backward.isDefEq.respectTransparency false
namespace QromOT.BatchOT.Global.HonestQPTState

open Cslib Cslib.Crypto.Protocols.UC Cslib.Crypto.Protocols.UC.Quantum
open QromOT.BatchOT QromOT.BatchOTq CertifiedNetworkCodecs CertifiedNetworkPorts

variable (P : Params)

/-- Primitive tape fields missing from the wire formats already in Params. -/
structure TapeFields where
  odd : BitCode {Δ : P.L // P.π Δ = 1}
  encryption : BitCode P.EncCoins
  keygen : BitCode P.KeyCoins

def rows {X : Type} (c : BitCode X) : BitCode (P.Row → X) :=
  (c.pi (Fintype.card P.Row)).transfer (Equiv.arrowCongr P.rowEnum (Equiv.refl _))

def sendCoins (T : TapeFields P) : BitCode (SendCoins P) :=
  let c := (rows P P.labCode).prod (T.odd.prod (P.saltCode.prod
    (P.offsetCode.prod (P.offsetCode.prod ((rows P T.encryption).prod P.outSaltCode)))))
  c.transfer {
    toFun s := (s.r,s.Δ₀,s.η,s.D₀,s.D₁,s.enc,s.ζ)
    invFun s := ⟨s.1,s.2.1,s.2.2.1,s.2.2.2.1,s.2.2.2.2.1,s.2.2.2.2.2.1,s.2.2.2.2.2.2⟩
    left_inv := by intro s; cases s; rfl
    right_inv := by intro s; rfl }

def recvCoins (T : TapeFields P) (D : Fields P) : BitCode (RecvCoins P) :=
  let c := (rows P zmod2Code).prod ((rows P T.keygen).prod ((rows P P.padCode).prod
    ((rows P P.padCode).prod (P.seedCode.prod D.outSeed))))
  c.transfer {
    toFun s := (s.b,s.key,s.z,s.d,s.ρ,s.ab)
    invFun s := ⟨s.1,s.2.1,s.2.2.1,s.2.2.2.1,s.2.2.2.2.1,s.2.2.2.2.2⟩
    left_inv := by intro s; cases s; rfl
    right_inv := by intro s; rfl }

def sender (T : TapeFields P) (D : Fields P) : BitCode (ReceiverRealReads.Memory P) :=
  let packetState := option ((flight4 P D).prod P.labCode)
  let c := (sendCoins P T).prod ((option (pairs P D)).prod
    (packetState.prod (BitCode.bool.prod ((realReply P D).prod (realReply P D)))))
  c.transfer {
    toFun s := (s.coins,s.pairs,s.sender,s.sentPayload,s.fromSender,s.fromReceiver)
    invFun s := ⟨s.1,s.2.1,s.2.2.1,s.2.2.2.1,s.2.2.2.2.1,s.2.2.2.2.2⟩
    left_inv := by intro s; cases s; rfl
    right_inv := by intro s; rfl }

private def phaseField : Fin 4 → Type := ![Unit, BitVec P.wb, P.Row → P.L, OTOutput P.Output]

private def phaseEquiv : FS.ReceiverPhase P ≃ Σ i, phaseField P i where
  toFun
    | .start => ⟨0,()⟩
    | .checking d => ⟨1,d⟩
    | .waiting lab => ⟨2,lab⟩
    | .done r => ⟨3,r⟩
  invFun := fun ⟨i,x⟩ => Fin.cases
    (motive := fun i => phaseField P i → FS.ReceiverPhase P) (fun _ => .start)
    (Fin.cases FS.ReceiverPhase.checking
      (Fin.cases FS.ReceiverPhase.waiting (Fin.cases FS.ReceiverPhase.done (fun j => nomatch j)))) i x
  left_inv := by intro x; cases x <;> rfl
  right_inv := by rintro ⟨i,x⟩; fin_cases i <;> rfl

private def outputValue (D : Fields P) : BitCode (OTOutput P.Output) :=
  (option (output P D)).transfer (show OTOutput P.Output ≃ Option P.Output from
    { toFun := fun | .aborted => none | .delivered x => some x
      invFun := fun | none => .aborted | some x => .delivered x
      left_inv := by intro x; cases x <;> rfl
      right_inv := by intro x; cases x <;> rfl })
def receiverPhase (D : Fields P) : BitCode (FS.ReceiverPhase P) :=
  let d := (BitCode.bits P.wb).transfer (bitVecEquiv P.wb)
  (BitCode.tagged (F := phaseField P) (Fin.cases BitCode.unit
    (Fin.cases d (Fin.cases (rows P P.labCode) (Fin.cases (outputValue P D) (fun j => nomatch j)))))).transfer (phaseEquiv P)


/-- A zero tag for a zero-width constructor uses only zero bits, including
the canonical right padding. -/
theorem tag_zero {n : ℕ} (h : 0 < n) {F : Fin n → Type}
    (A : (i : Fin n) → BitCode (F i)) (z : F ⟨0,h⟩) (hz : (A ⟨0,h⟩).width = 0) :
    (BitCode.tagged A).enc ⟨⟨0,h⟩,z⟩ = fun _ => false := by
  rw [BitCode.taggedBy_enc]
  funext i
  refine Fin.addCases ?_ ?_ i
  · intro j
    simp [BitCode.natBits]
  · intro j
    simp [BitCode.padBits, hz]

theorem initialPhase_zero (D : Fields P) :
    (receiverPhase P D).enc .start = fun _ => false := by
  unfold receiverPhase
  rw [BitCode.transfer_enc]
  apply tag_zero
  rfl


def localState (T : TapeFields P) (D : Fields P) : BitCode (OTReal.Local P) :=
  let c := (sender P T D).prod ((recvCoins P T D).prod ((option (choice P)).prod (receiverPhase P D)))
  c.transfer {
    toFun s := (s.sender,s.r,s.choice,s.receiver)
    invFun s := ⟨s.1,s.2.1,s.2.2.1,s.2.2.2⟩
    left_inv := by intro s; cases s; rfl
    right_inv := by intro s; rfl }

/-- The specialized C={1} branch stores only the sender's six fields. -/
def StateAt (C : Finset (Fin 2)) := if C = {1} then ReceiverRealReads.Memory P else OTReal.Local P

def codeAt (T : TapeFields P) (D : Fields P) (C : Finset (Fin 2)) : BitCode (StateAt P C) :=
  if h : C = {1} then (sender P T D).transfer (Equiv.cast (ite_eq_left h))
  else (localState P T D).transfer (Equiv.cast (ite_eq_right h))


theorem sendCoins_width (T : TapeFields P) : (sendCoins P T).width =
    Fintype.card P.Row * P.labCode.width +
      (T.odd.width + (P.saltCode.width + (P.offsetCode.width + (P.offsetCode.width +
        (Fintype.card P.Row * T.encryption.width + P.outSaltCode.width))))) := rfl

theorem recvCoins_width (T : TapeFields P) (D : Fields P) : (recvCoins P T D).width =
    Fintype.card P.Row * zmod2Code.width + (Fintype.card P.Row * T.keygen.width +
      (Fintype.card P.Row * P.padCode.width + (Fintype.card P.Row * P.padCode.width +
        (P.seedCode.width + D.outSeed.width)))) := rfl

theorem phase_width_le (D : Fields P) : (receiverPhase P D).width ≤
    3 + P.wb + Fintype.card P.Row * P.labCode.width + P.n * D.message.width := by
  simp only [receiverPhase, BitCode.transfer_width, BitCode.taggedBy_width, BitCode.supWidth,
    Equiv.refl_symm, Equiv.refl_apply]
  have aux : ∀ i : Fin 4,
      (Fin.cases (motive := fun i => BitCode (phaseField P i)) BitCode.unit
        (Fin.cases ((BitCode.bits P.wb).transfer (bitVecEquiv P.wb))
          (Fin.cases (rows P P.labCode) (Fin.cases (outputValue P D) (fun j => nomatch j)))) i).width ≤
      1 + P.wb + Fintype.card P.Row * P.labCode.width + P.n * D.message.width := by
    intro i
    fin_cases i
    · exact Nat.zero_le _
    · change P.wb ≤ _
      omega
    · change Fintype.card P.Row * P.labCode.width ≤ _
      omega
    · change (outputValue P D).width ≤ _
      rw [outputValue, BitCode.transfer_width, option_width]
      change 1 + P.n * D.message.width ≤ _
      omega
  apply Nat.le_trans (Nat.add_le_add_left (Finset.sup_le (fun i _ => aux i)) 2)
  omega


def senderCap (T : TapeFields P) (D : Fields P) : ℕ :=
  (sendCoins P T).width + (1 + P.n * (2 * D.message.width)) +
    (1 + (flight4 P D).width + P.labCode.width) + 1 + 2 * (3 + flightWidths P D)

theorem sender_width_le (T : TapeFields P) (D : Fields P) :
    (sender P T D).width ≤ senderCap P T D := by
  simp only [sender, BitCode.transfer_width, BitCode.prod_width, option_width,
    pairs, BitCode.pi_width, BitCode.bool_width, senderCap]
  have h := realReply_width_le P D
  omega

def cap (T : TapeFields P) (D : Fields P) : ℕ :=
  senderCap P T D + (recvCoins P T D).width + (1 + P.n) +
    (3 + P.wb + Fintype.card P.Row * P.labCode.width + P.n * D.message.width)

theorem local_width_le (T : TapeFields P) (D : Fields P) :
    (localState P T D).width ≤ cap P T D := by
  have hs := sender_width_le P T D
  have hρ := phase_width_le P D
  simp only [localState, BitCode.transfer_width, BitCode.prod_width, option_width, choice, BitCode.pi_width, cap]
  change (sender P T D).width + ((recvCoins P T D).width + ((1 + P.n * 1) + (receiverPhase P D).width)) ≤ _
  rw [Nat.mul_one]
  omega

theorem codeAt_width_le (T : TapeFields P) (D : Fields P) (C : Finset (Fin 2)) :
    (codeAt P T D C).width ≤ cap P T D := by
  unfold codeAt
  split
  · rw [BitCode.transfer_width]
    have h := sender_width_le P T D
    unfold cap
    omega
  · rw [BitCode.transfer_width]
    exact local_width_le P T D


variable {Sid : Type} [Session Sid] [Nonempty P.Table] [Nonempty P.Seed] [Nonempty P.OutSeed]
  [Nonempty {Δ : P.L // P.π Δ = 1}] [Nonempty P.Salt] [Nonempty P.Offset] [Nonempty P.OutSalt]

theorem state_eq (sid : Sid) (encS : ProbComp P.EncCoins) (keyS : ProbComp P.KeyCoins)
    (k : ℕ) (C : Finset (Fin 2)) : (CertifiedReal.protocol sid encS keyS k C).State = StateAt P C := by
  change (OTReal.protocol sid encS keyS k C).State = _
  unfold OTReal.protocol StateAt
  by_cases h : C = {1}
  · rw [ite_eq_left h, ite_eq_left h]
    rfl
  · rw [ite_eq_right h, ite_eq_right h]

def native (T : TapeFields P) (D : Fields P) (sid : Sid) (encS : ProbComp P.EncCoins)
    (keyS : ProbComp P.KeyCoins) (k : ℕ) (C : Finset (Fin 2)) :
    BitCode (CertifiedReal.protocol sid encS keyS k C).State :=
  (codeAt P T D C).transfer (Equiv.cast (state_eq P sid encS keyS k C))

def wordCodec {X : Type} (c : BitCode X) (fallback : X) : WordCodec X where
  enc := word c
  decode := readWord c fallback
  decode_enc := readWord_word c fallback

theorem wordCodec_width {X : Type} (c : BitCode X) (fallback s : X) :
    ((wordCodec c fallback).enc s).length = c.width := List.length_ofFn

end QromOT.BatchOT.Global.HonestQPTState
