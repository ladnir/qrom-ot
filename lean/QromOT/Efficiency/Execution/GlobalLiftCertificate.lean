import QromOT.Efficiency.Execution.GlobalLift

/-! # Strict QPT certificates for the actual global adversary lift -/

noncomputable section
set_option backward.isDefEq.respectTransparency false
namespace QromOT.BatchOT.Global.CertifiedGlobalLift

open Cslib Cslib.Quantum Cslib.Probability Cslib.Crypto.Protocols.UC Cslib.Crypto.Protocols.UC.Quantum
open Turing.MultiTapeTM DepWordInterface
open scoped Cslib.OracleSpec

variable {n : ℕ} {In Out NQ NR AQ AR G O : ℕ → Type}
  {LP : (k : ℕ) → Fin n × In k → Type} {LN : (k : ℕ) → NQ k → Type}
  {LA : (k : ℕ) → AQ k → Type} {LG GS : (k : ℕ) → G k → Type}
  {iP : DepWordInterface (fun k => partySpec n (In k) (Out k))}
  {iN : DepWordInterface (fun k => netSpec (NQ k) (NR k))}
  {iA : DepWordInterface (fun k => netSpec (AQ k) (AR k))}
  {iG : DepWordInterface GS}
  {cP : ∀ k, Fin n × In k → ℕ} {cN : ∀ k, NQ k → ℕ}
  {cA : ∀ k, AQ k → ℕ} {cG : ∀ k, G k → ℕ}
  {lP : ∀ k q, LP k q ≃ Fin (cP k q)}
  {lN : ∀ k q, LN k q ≃ Fin (cN k q)}
  {lA : ∀ k q, LA k q ≃ Fin (cA k q)}
  {lG : ∀ k q, LG k q ≃ Fin (cG k q)}

variable {M : Base (O := O) (n := n) (NQ := NQ) (NR := NR) (AQ := AQ) (AR := AR)
  (LN := LN) (LA := LA) (LG := LG) (GS := GS)}

variable (cert : DepQPTCertificate M (iN.sum iG) iA (lendSum lN lG) lA)
variable (normP : iP.UniformNormalization) (normG : iG.UniformNormalization)
  (cardP : DepLift.HasLendCard n iP cP) (cardG : DepLift.HasLendCard n iG cG)

abbrev Ch (iP : DepWordInterface (fun k => partySpec n (In k) (Out k)))
    (iA : DepWordInterface (fun k => netSpec (AQ k) (AR k))) (iG : DepWordInterface GS) :=
  (iP.Channel ⊕ iA.Channel) ⊕ iG.Channel


section Pass

variable {ι : ℕ → Type} {R : (k : ℕ) → ι k → Type}
  {iR : DepWordInterface R} {cR : ∀ k, ι k → ℕ}

theorem passWord_ppt (normal : iR.UniformNormalization) (card : DepLift.HasLendCard n iR cR)
    {Ch : Type} [Finite Ch] (ch : iR.Channel) :
    ComputableInPolyTime
      (fun x : DepLift.Input n Ch => DepLift.passWord iR cR x.1.secParam ch x.2.1.2)
      (DepLift.inputEnc n Ch) encBits := by
  let Call := DepLift.Input n Ch
  let enc := DepLift.inputEnc n Ch
  have hreq := normal.request
  have hw : ComputableInPolyTime (fun x : Call => iR.requestNormalize x.1.secParam ch x.2.1.2)
      enc encBits := by
    unfold enc DepLift.inputEnc encHandlerCall normInput at *
    realize_ppt
  have hn : ComputableInPolyTime
      (fun x : Call => cR x.1.secParam (iR.decodeQuery x.1.secParam ch x.2.1.2))
      enc encUnary := card.comp (g := fun x : Call => (x.1, ch, x.2.1.2))
        (by unfold enc DepLift.inputEnc encHandlerCall; realize_ppt)
  exact (ComputableInPolyTime.of_eq
    (encIn := encProd encBits (encList encUnary)) (encOut := encBits)
    (f := fun x => encProd encBits (encList encUnary) x) fun _ => rfl).comp
      (hw.prod (ComputableInPolyTime.range.comp hn))

theorem pass_ppt (normal : iR.UniformNormalization) (card : DepLift.HasLendCard n iR cR)
    (op : DeviceOperation ⊕ ((iP.Channel ⊕ iN.Channel) ⊕ iG.Channel)) (ch : iR.Channel) :
    IsOraclePPTOn (DepLift.inputEnc n (Ch iP iA iG)) (encProd encBits encBits)
      (fun x : DepLift.Input n (Ch iP iA iG) =>
        (fun r => (iR.replyNormalize x.1.secParam ch r,
          (cert.codec x.1.secParam x.1.corrupted).enc
            ((cert.codec x.1.secParam x.1.corrupted).decode x.2.2))) <$>
          (List.take x.1.replyBound <$>
            ProbOracleComp.query
              (op, DepLift.passWord iR cR x.1.secParam ch x.2.1.2))) := by
  let Call := DepLift.Input n (Ch iP iA iG)
  let enc := DepLift.inputEnc n (Ch iP iA iG)
  have hcap : ComputableInPolyTime (fun x : Call => x.1.replyBound) enc encUnary := by
    unfold enc DepLift.inputEnc encHandlerCall
    realize_ppt
  have hpost : ComputableInPolyTime
      (fun x : Call × List Bool => (iR.replyNormalize x.1.1.secParam ch x.2,
        (cert.codec x.1.1.secParam x.1.1.corrupted).enc
          ((cert.codec x.1.1.secParam x.1.1.corrupted).decode x.1.2.2)))
      (encProd enc encBits) (encProd encBits encBits) := by
    have hr := normal.reply
    have hs := cert.normalize
    unfold enc DepLift.inputEnc encHandlerCall normInput at *
    realize_ppt
  exact (IsOraclePPTOn.query_take op (passWord_ppt normal card ch) hcap).map_with hpost

end Pass

include normP normG cardP cardG in
theorem handle_ppt :
    IsOraclePPTOn (Operation := DeviceOperation ⊕ ((iP.Channel ⊕ iN.Channel) ⊕ iG.Channel))
      (DepLift.inputEnc n (Ch iP iA iG)) (encProd encBits encBits)
      (fun x => Step (lP := lP) cert x.1 x.2.1 x.2.2) := by
  let Call := DepLift.Input n (Ch iP iA iG)
  let enc := DepLift.inputEnc n (Ch iP iA iG)
  have hcap : ComputableInPolyTime (fun x : Call => x.1.replyBound) enc encUnary := by
    unfold enc DepLift.inputEnc encHandlerCall
    realize_ppt
  refine IsOraclePPTOn.finite_cases (input := enc) (tagEncoding := encFinite _)
    (tag := fun x : Call => x.2.1.1)
    (branch := fun ch x => Step (lP := lP) cert x.1 (ch,x.2.1.2) x.2.2)
    (by unfold enc DepLift.inputEnc encHandlerCall; realize_ppt) ?_
  rintro ((ch | ch) | ch)
  · exact (pass_ppt cert normP cardP (Sum.inr (.inl (.inl ch))) ch).of_eq
      (fun x => (step_party (lP := lP) cert x.1 ch x.2.1.2 x.2.2).symm)
  · have hprepare : ComputableInPolyTime (fun x : Call => (x.1, (ch, x.2.1.2), x.2.2))
        enc (DepLift.inputEnc n iA.Channel) := by
      unfold enc DepLift.inputEnc encHandlerCall
      realize_ppt
    have hbase := cert.handle.preprocess hprepare
    exact (hbase.isOraclePPTOn_simulate
      (operationEncoding := encFinite (DeviceOperation ⊕ (iN.Channel ⊕ iG.Channel)))
      (handler := fun x : Call => retag (CP := iP.Channel) (CN := iN.Channel) (CG := iG.Channel)
        x.1.replyBound)
      (prepare := id) ComputableInPolyTime.id' (retag_ppt hcap)).of_eq
      (fun x => (step_adv (lP := lP) cert x.1 ch x.2.1.2 x.2.2).symm)
  · exact (pass_ppt cert normG cardG (Sum.inr (.inr ch)) ch).of_eq
      (fun x => (step_setup (lP := lP) cert x.1 ch x.2.1.2 x.2.2).symm)

include cert cardP cardG in
theorem lendCard_ppt :
    DepLift.HasLendCard n (output iP iA iG) (fun k => Sum.elim (Sum.elim (cP k) (cA k)) (cG k)) := by
  let X := PPTParam n × (Ch iP iA iG × List Bool)
  let enc := encProd (encPPTParam n) (encProd (encFinite (Ch iP iA iG)) encBits)
  refine ComputableInPolyTime.finite_cases (input := enc) (tagEncoding := encFinite _)
    (tag := fun x : X => x.2.1)
    (branch := fun ch x => Sum.elim (Sum.elim (cP x.1.secParam) (cA x.1.secParam)) (cG x.1.secParam)
      ((output iP iA iG).decodeQuery x.1.secParam ch x.2.2)) (by unfold enc; realize_ppt) ?_
  rintro ((ch | ch) | ch)
  · exact cardP.comp (g := fun x : X => (x.1,ch,x.2.2)) (by unfold enc; realize_ppt)
  · exact cert.lendCard.comp (g := fun x : X => (x.1,ch,x.2.2)) (by unfold enc; realize_ppt)
  · exact cardG.comp (g := fun x : X => (x.1,ch,x.2.2)) (by unfold enc; realize_ppt)

private theorem lift_elementary {k : ℕ} {V α : Type}
    {program : ProbOracleComp (QPorts V (Sum.elim (LN k) (LG k))
      (netSpec (NQ k) (NR k) ⊕ₒ GS k)) α}
    (h : OracleComp.QueriesSatisfy IsElementaryReq program) :
    OracleComp.QueriesSatisfy IsElementaryReq
      (ProbOracleComp.simulate (liftNetImportsWithG (LP := LP k) (Out := Out k)) program) := by
  induction program using ProbOracleComp.induction with
  | pure => exact .pure _
  | sample_bind m f ih =>
    rw [ProbOracleComp.sample_unifFin] at h
    rw [ProbOracleComp.simulate_bind, ProbOracleComp.simulate_sample, ProbOracleComp.sample_unifFin]
    exact (OracleComp.QueriesSatisfy.query (p := IsElementaryReq) (q := .inl m) trivial).bind
      (fun r => ih r ((OracleComp.QueriesSatisfy.liftBind_iff.mp h).2 r))
  | query_bind q f ih =>
    obtain ⟨hq,hf⟩ := OracleComp.QueriesSatisfy.liftBind_iff.mp h
    rw [ProbOracleComp.simulate_bind, ProbOracleComp.simulate_query]
    apply OracleComp.QueriesSatisfy.bind
    · rcases q with ⟨n,w,a⟩ | ⟨q | g,w⟩
      · cases a <;> exact .query hq
      · exact .query trivial
      · exact .query trivial
    · exact fun r => ih r (hf r)

/-- The original adversary may use a shared setup itself. Adding pass-through
party and setup ports preserves strict QPT for the actual native lift. -/
def certificate :
    DepQPTCertificate (machine (LP := LP) (Out := Out) M) (input iP iN iG) (output iP iA iG)
      (lendSum (lendSum lP lN) lG) (lendSum (lendSum lP lA) lG) where
  codec := cert.codec
  own := cert.own
  init := cert.init
  handle := handle_ppt cert normP normG cardP cardG
  normalize := cert.normalize
  lendCard := lendCard_ppt cert cardP cardG
  growth := cert.growth
  growth_poly := cert.growth_poly
  preserve p := by
    rintro ⟨(ch | ch) | ch,w⟩ s result hs
    · change (M p.secParam p.corrupted).State at s
      change result ∈ OracleComp.support (Step (lP := lP) cert p (.inl (.inl ch),w)
        ((cert.codec p.secParam p.corrupted).enc s)) at hs
      rw [step_party, WordCodec.decode_enc, OracleComp.mem_supportWith_map_iff] at hs
      obtain ⟨_,_,rfl⟩ := hs
      exact Nat.le_add_right _ _
    · change (M p.secParam p.corrupted).State at s
      change result ∈ OracleComp.support (Step (lP := lP) cert p (.inl (.inr ch),w)
        ((cert.codec p.secParam p.corrupted).enc s)) at hs
      rw [step_adv] at hs
      exact cert.preserve p (ch,w) s result (support_retag _ _ hs)
    · change (M p.secParam p.corrupted).State at s
      change result ∈ OracleComp.support (Step (lP := lP) cert p (.inr ch,w)
        ((cert.codec p.secParam p.corrupted).enc s)) at hs
      rw [step_setup, WordCodec.decode_enc, OracleComp.mem_supportWith_map_iff] at hs
      obtain ⟨_,_,rfl⟩ := hs
      exact Nat.le_add_right _ _
  elementary k C q s := by
    rcases q with (p | q) | g
    · erw [QMachine.gLiftAdversary_handle_party, OracleComp.queriesSatisfy_map_iff]
      exact .query trivial
    · erw [QMachine.gLiftAdversary_handle_adv]
      exact lift_elementary (cert.elementary k C q s)
    · erw [QMachine.gLiftAdversary_handle_setup, OracleComp.queriesSatisfy_map_iff]
      exact .query trivial

theorem isDepQPTFamily
    (h : QMachine.IsDepQPTFamily M (iN.sum iG) iA (lendSum lN lG) lA)
    (normP : iP.UniformNormalization) (normG : iG.UniformNormalization)
    (cardP : DepLift.HasLendCard n iP cP) (cardG : DepLift.HasLendCard n iG cG) :
    QMachine.IsDepQPTFamily (machine (LP := LP) (Out := Out) M)
      (input iP iN iG) (output iP iA iG)
      (lendSum (lendSum lP lN) lG) (lendSum (lendSum lP lA) lG) :=
  h.map fun cert => certificate cert normP normG cardP cardG

end QromOT.BatchOT.Global.CertifiedGlobalLift
