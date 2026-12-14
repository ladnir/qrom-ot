import QromOT.Efficiency.Simulator.Resampled

/-! # State, placement and growth obligations for the sampled simulator -/

noncomputable section
set_option backward.isDefEq.respectTransparency false
namespace QromOT.BatchOT.Global.SimQPT

open Cslib Cslib.Probability Cslib.Crypto.Protocols.UC Cslib.Crypto.Protocols.UC.Quantum
open Turing.MultiTapeTM DepWordInterface CertifiedPartyUniform
open QromOT.BatchOTq CertifiedNetworkPorts CertifiedNetworkCodecs CertifiedProfile
open HonestQPTState (TapeFields wordCodec wordCodec_width)

variable {Sid : Type} [Session Sid] [DecidableEq Sid] {F : ℕ → Params}
  [∀ k, Nonempty (F k).Table] [∀ k, Nonempty (F k).Seed] [∀ k, Nonempty (F k).OutSeed]
  [∀ k, Nonempty {Δ : (F k).L // (F k).π Δ = 1}]
  [∀ k, Nonempty (F k).Salt] [∀ k, Nonempty (F k).Offset] [∀ k, Nonempty (F k).OutSalt]
  (I : Instances F) (D : ∀ k, Fields (F k)) (sid : Sid)
  (T : ∀ k, TapeFields (F k)) (tail : ∀ k, BitCode (I.hide k).Tail)
  (draw : Samplers I sid) (fallback : ∀ k C, NativeState I sid k C)

theorem normalize_state (w : WidthFields F T D I.hide tail)
    (v : FieldImages F T D I.hide tail)
    (hd : ∀ C, ComputableInPolyTime (fun k => word (stateCode I D sid T tail k C) (fallback k C))
      encUnary encBits) :
    ComputableInPolyTime
      (fun x : PPTParam 2 × List Bool =>
        (codec I D sid T tail draw fallback x.1.secParam x.1.corrupted).enc
          ((codec I D sid T tail draw fallback x.1.secParam x.1.corrupted).decode x.2))
      (encProd (encPPTParam 2) encBits) encBits := by
  let E := encProd (encPPTParam 2) encBits
  have hk : ComputableInPolyTime (fun p : PPTParam 2 => p.secParam) (encPPTParam 2) encUnary := by
    fun_prop
  have hc : ComputableInPolyTime (fun p : PPTParam 2 => p.corrupted) (encPPTParam 2)
      (encFinite (Finset (Fin 2))) := by fun_prop
  have hf : ComputableInPolyTime (fun x : PPTParam 2 × List Bool => (x.1.secParam,x.2))
      E encSizedWord := (hk.comp (ComputableInPolyTime.fst _ _)).prod (ComputableInPolyTime.snd _ _)
  let step (C : Finset (Fin 2)) (x : PPTParam 2 × List Bool) :=
    word (stateCode I D sid T tail x.1.secParam C)
      (readWord (stateCode I D sid T tail x.1.secParam C) (fallback x.1.secParam C) x.2)
  have hs (C : Finset (Fin 2)) : ComputableInPolyTime (step C) E encBits := by
    have hv := valid_transfer (fun k => codeAt (F k) (T k) (D k) (tail k) C)
      (fun k => Equiv.cast (state_eq (F k) sid (I.enc k) (I.key k) (I.cfg k) (I.hide k) k C)) (valid_codeAt w v C)
    change HasValidation (fun k => stateCode I D sid T tail k C) at hv
    have hh := (normalize_ppt (fun k => stateCode I D sid T tail k C) _ hv (hd C)).comp hf
    simpa only [step,Function.comp_def] using hh
  exact ComputableInPolyTime.finite_cases (hc.comp (ComputableInPolyTime.fst _ _)) hs

variable {AQ AR : ℕ → Type} {LA : (k : ℕ) → ℕ → AQ k → Type}
  (external : Computational.Presentation (fun k => LA k k) (fun k => netSpec (AQ k) (AR k)))

omit [∀ k, Nonempty (F k).Table] [∀ k, Nonempty (F k).Seed] [∀ k, Nonempty (F k).OutSeed]
  [∀ k, Nonempty {Δ : (F k).L // (F k).π Δ = 1}]
  [∀ k, Nonempty (F k).Salt] [∀ k, Nonempty (F k).Offset] [∀ k, Nonempty (F k).OutSalt] in
theorem lendCard :
    DepLift.HasLendCard 2 (realRouted F D external).words (realRouted F D external).card := by
  apply (ComputableInPolyTime.const 0).of_enc_eq
  intro x
  congr 1
  rcases (realRouted F D external).words.decodeQuery x.1.secParam x.2.1 x.2.2 with q | q <;> rfl

theorem machine_elementary (k : ℕ) (C : Finset (Fin 2))
    (q : AuthenticatedReceiver.Control (F k)) (s : (machine I sid draw k C).State) :
    OracleComp.QueriesSatisfy IsElementaryReq (((machine I sid draw k C).handle q).run s) := by
  change OracleComp.QueriesSatisfy IsElementaryReq (ProbOracleComp.simulate _
    ((((Native I sid k).machine k C).handle q).run s))
  apply CertifiedSimLower.satisfies_simulate (p := IsElementaryReq) (p' := IsElementaryReq) (fun _ => trivial)
  · rintro (⟨n,e,a⟩ | ⟨q | q,e⟩) h
    · cases a <;> exact .query h
    · exact .query trivial
    · exact .query trivial
  · exact CertifiedSimLowerAll.controller_elementary sid (I.enc k) (I.key k) (I.cfg k) (I.hide k) k C q s

abbrev imported := ((CertifiedNetworkIdeal.idealRouted F D sid external).words.sum (CertifiedSetupWords.words F sid))
abbrev exported := (realRouted F D external).words
abbrev importedLend :=
  lendSum (CertifiedNetworkIdeal.idealRouted F D sid external).lend (CertifiedSetupWords.presentation F sid).lend
abbrev exportedLend := (realRouted F D external).lend

abbrev Step :=
  qWordHandleDep (machine I sid draw) (imported D sid external) (exported D external)
    (importedLend D sid external) (exportedLend D external) (own I sid) (codec I D sid T tail draw fallback)

abbrev InitPPT := IsPPTOn (encPPTParam 2) encBits
    (fun p => (codec I D sid T tail draw fallback p.secParam p.corrupted).enc <$>
      draw.simulator p.secParam p.secParam p.corrupted)

abbrev HandlePPT := IsOraclePPTOn
    (encHandlerCall (encPPTParam 2) (encFinite (exported D external).Channel) encBits)
    (encProd encBits encBits) (fun x => Step I D sid T tail draw fallback external x.1 x.2.1 x.2.2)

/-- Package the state and structural obligations independently of the sampler
and word activation certificates. The initializer is the supplied resampled
sampler, never the original exact non-dyadic law. -/
def certificate (w : WidthFields F T D I.hide tail) (v : FieldImages F T D I.hide tail)
    (hd : ∀ C, ComputableInPolyTime (fun k => word (stateCode I D sid T tail k C) (fallback k C)) encUnary encBits)
    (init : InitPPT I D sid T tail draw fallback)
    (handle : HandlePPT I D sid T tail draw fallback external) :
    SampledCert I D sid external draw where
  codec := codec I D sid T tail draw fallback
  own := own I sid
  init := init
  handle := handle
  normalize := normalize_state I D sid T tail draw fallback w v hd
  lendCard := lendCard D external
  growth := fun _ _ => 0
  growth_poly := PolyBounded.const 0
  preserve := fun p q s r hr => by
    simp only [Nat.add_zero]
    exact preserve_fixed I D sid T tail draw fallback external p q s r hr
  elementary := machine_elementary I sid draw

end QromOT.BatchOT.Global.SimQPT
