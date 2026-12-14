import QromOT.Efficiency.Honest.FinalStep

/-! One strict-QPT family certificate for the real authenticated OT handler. -/

noncomputable section
set_option backward.isDefEq.respectTransparency false
namespace QromOT.BatchOT.Global.HonestQPTFamily

open Cslib Cslib.Quantum Cslib.Probability Cslib.Crypto.Protocols.UC Cslib.Crypto.Protocols.UC.Quantum
open QromOT.BatchOT QromOT.BatchOTq CertifiedNetworkPorts CertifiedNetworkCodecs HonestQPTState CertifiedPartyUniform
open HonestQPTReadWord HonestQPTField
open HonestQPTFrame (FieldWidths FieldValidity schedule_normalize)
open HonestQPTFirst (LocalWidths)
open HonestQPTTags (CheckIndex)
open HonestQPTSender (OddWord)
open Turing.MultiTapeTM ComputableInPolyTime DepWordInterface

variable {F : ℕ → Params} {Sid : Type} [Session Sid]
  [∀ k, Nonempty (F k).Table] [∀ k, Nonempty (F k).Seed] [∀ k, Nonempty (F k).OutSeed]
  [∀ k, Nonempty {Δ : (F k).L // (F k).π Δ = 1}]
  [∀ k, Nonempty (F k).Salt] [∀ k, Nonempty (F k).Offset] [∀ k, Nonempty (F k).OutSalt]
  (B : Data F) (D : ∀ k, Fields (F k)) (T : ∀ k, TapeFields (F k)) (sid : Sid)

structure WordAlgorithms (R : ReadFields F sid) where
  widths : FieldWidths F D T
  validity : FieldValidity F D T
  addressWidths : LocalWidths F
  algebra : Algebra F D
  crypto : Crypto F D T
  odd : OddWord F T
  index : CheckIndex F D
  seed : ComputableInPolyTime (fun k => word (F k).seedCode (B.seed k)) encUnary encBits
  defaultSend : ComputableInPolyTime (fun k => word (sendCoins (F k) (T k)) (B.defaultSend k)) encUnary encBits
  defaultRecv : ComputableInPolyTime (fun k => word (recvCoins (F k) (T k) (D k)) (B.defaultRecv k)) encUnary encBits
  sendDraw : IsPPTOn (encPPTParam 2) encBits
    (fun p => word (sendCoins (F p.secParam) (T p.secParam)) <$> B.sendDraw p.secParam)
  recvDraw : IsPPTOn (encPPTParam 2) encBits
    (fun p => word (recvCoins (F p.secParam) (T p.secParam) (D p.secParam)) <$> B.recvDraw p.secParam)
  table : R.fallback = B.table

set_option maxHeartbeats 1200000 in
theorem wordStep_ppt (R : ReadFields F sid) (W : WordAlgorithms B D T sid R) :
    IsOraclePPTOn (callEnc D) (encProd encBits encBits)
      (wordStep B D T sid R W.algebra W.crypto W.odd W.index) := by
  let w := W.widths
  let v := W.validity
  let E := callEnc D
  have hp : ComputableInPolyTime (fun x : Call D => x.1) E (encPPTParam 2) := by
    unfold E callEnc encHandlerCall
    fun_prop
  have hraw : ComputableInPolyTime (fun x : Call D => x.2.1.2) E encBits := by
    unfold E callEnc encHandlerCall
    fun_prop
  have hst : ComputableInPolyTime (fun x : Call D => x.2.2) E encBits := by
    unfold E callEnc encHandlerCall
    fun_prop
  have htag : ComputableInPolyTime (fun x : Call D => x.2.1.1) E (encFinite (exported D).Channel) := by
    unfold E callEnc encHandlerCall
    fun_prop
  have hk₀ : ComputableInPolyTime (fun p : PPTParam 2 => p.secParam) (encPPTParam 2) encUnary := by fun_prop
  have hc : ComputableInPolyTime (fun p : PPTParam 2 => p.corrupted) (encPPTParam 2)
      (encFinite (Finset (Fin 2))) := by fun_prop
  let hk := hk₀.comp hp
  let hC := hc.comp hp
  let ht := decide_eq' hC (ComputableInPolyTime.const ({1} : Finset (Fin 2)))
  have hm (i : Fin 2) : ComputableInPolyTime (fun x : Call D => decide (i ∈ x.1.corrupted)) E encBool :=
    (ComputableInPolyTime.of_finite (fun C : Finset (Fin 2) => decide (i ∈ C))).comp hC
  let hs := (normalize B D T sid w v W.defaultSend W.defaultRecv).comp (hp.prod hst)
  let sized := hk.prod hraw
  let hparty := (normalize_ppt (fun k => partyRequest (F k) (D k)) (fun _ => (0,.query))
    (valid_partyRequest F D w.n w.message v.message) (defaultRequest_ppt F D w.n w.message)).comp sized
  let hschedule := (schedule_normalize w v).comp sized
  have hpart := (ComputableInPolyTime.ite ht (HonestQPTParty.senderParty_lift w hk hparty hs)
    (HonestQPTParty.localParty_lift w hk hparty hs (hm 0) (hm 1))).isOraclePPTOn
    (Operation := DeviceOperation ⊕ Bool)
  have hsch := IsOraclePPTOn.ite ht
    (HonestQPTSchedule.senderSchedule_lift sid R W.algebra W.crypto W.odd W.index B.seed w v
      W.addressWidths W.seed hk hschedule hs)
    (HonestQPTSchedule.localSchedule_lift sid R W.algebra W.crypto W.odd W.index B.seed w v
      W.addressWidths W.seed hk hschedule hs (hm 0) (hm 1))
  have hbranch (t : (exported D).Channel) : IsOraclePPTOn E (encProd encBits encBits)
      (fun x : Call D => wordStep B D T sid R W.algebra W.crypto W.odd W.index ⟨x.1,(t,x.2.1.2),x.2.2⟩) := by
    cases t with
    | inl a =>
      cases a
      refine hpart.of_eq ?_
      intro x
      simp only [wordStep,partyActivation]
      by_cases h : x.1.corrupted = {1} <;> simp [h,normalizeMemory,normalizeParty]
    | inr a =>
      cases a
      refine hsch.of_eq ?_
      intro x
      simp only [wordStep,scheduleActivation]
      by_cases h : x.1.corrupted = {1} <;> simp [h,normalizeMemory,normalizeSchedule]
  exact (IsOraclePPTOn.finite_cases htag hbranch).of_eq (fun ⟨p,⟨t,q⟩,s⟩ => rfl)

def certificate (R : ReadFields F sid) (W : WordAlgorithms B D T sid R) :
    DepQPTCertificate (machine B sid) (CertifiedSetupWords.words F sid) (exported D)
      (CertifiedSetupWords.presentation F sid).lend lendCard where
  codec := codec B D T sid
  own := own
  init := init_ppt B D T sid W.widths W.sendDraw W.recvDraw
  handle := (wordStep_ppt B D T sid R W).of_eq (wordStep_exact B D T sid R W.algebra W.crypto W.odd W.index W.table)
  normalize := normalize B D T sid W.widths W.validity W.defaultSend W.defaultRecv
  lendCard := lends_zero D
  growth := fun _ _ => 0
  growth_poly := PolyBounded.const 0
  preserve := fun p q s r h => by
    simp only [Nat.add_zero]
    exact preserve B D T sid p q s r h
  elementary := elementary B sid

end QromOT.BatchOT.Global.HonestQPTFamily
