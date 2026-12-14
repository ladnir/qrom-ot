import QromOT.Efficiency.Simulator.Explicit.Codec
import QromOT.Efficiency.Simulator.Explicit.Elementary

/-! # Structural eligibility obligations for the explicit resampled simulator -/

noncomputable section
set_option backward.isDefEq.respectTransparency false
namespace QromOT.BatchOT.Global.SimQPTExplicit

open Cslib Cslib.Probability Cslib.Crypto.Protocols.UC Cslib.Crypto.Protocols.UC.Quantum
open Turing.MultiTapeTM DepWordInterface
open QromOT.BatchOTq CertifiedProfile CertifiedNetworkPorts
open SimQPT (WidthFields FieldImages imported exported importedLend exportedLend own)
open HonestQPTState (TapeFields)

variable {Sid : Type} [Session Sid] [DecidableEq Sid] {F : ℕ → Params}
  [∀ k, Nonempty (F k).Table] [∀ k, Nonempty (F k).Seed] [∀ k, Nonempty (F k).OutSeed]
  [∀ k, Nonempty {Δ : (F k).L // (F k).π Δ = 1}]
  [∀ k, Nonempty (F k).Salt] [∀ k, Nonempty (F k).Offset] [∀ k, Nonempty (F k).OutSalt]
  (I : Instances F) (D : ∀ k, CertifiedNetworkCodecs.Fields (F k)) (sid : Sid)
  (T : ∀ k, TapeFields (F k)) (tail : ∀ k, BitCode (I.hide k).Tail)
  (d : ∀ k, Defaults (F k)) (draw : Samplers I sid) (fallback : ∀ k C, SimQPT.NativeState I sid k C)

theorem explicit_machine_elementary (k : ℕ) (C : Finset (Fin 2))
    (q : AuthenticatedReceiver.Control (F k)) (s : (explicitMachine I sid d draw k C).State) :
    OracleComp.QueriesSatisfy IsElementaryReq (((explicitMachine I sid d draw k C).handle q).run s) := by
  change OracleComp.QueriesSatisfy IsElementaryReq (ProbOracleComp.simulate _
    ((((explicitController I sid d k).machine k C).handle q).run s))
  apply CertifiedSimLower.satisfies_simulate (p := IsElementaryReq) (p' := IsElementaryReq) (fun _ => trivial)
  · rintro (⟨n,e,a⟩ | ⟨q | q,e⟩) h
    · cases a <;> exact .query h
    · exact .query trivial
    · exact .query trivial
  · exact controller_elementary (d k) sid (I.enc k) (I.key k) (I.cfg k) (I.hide k) k C q s

variable {AQ AR : ℕ → Type} {LA : (k : ℕ) → ℕ → AQ k → Type}
  (external : Computational.Presentation (fun k => LA k k) (fun k => netSpec (AQ k) (AR k)))

abbrev ExplicitCert :=
  DepQPTCertificate (explicitMachine I sid d draw) (imported D sid external) (exported D external)
    (importedLend D sid external) (exportedLend D external)

abbrev ExplicitHandlePPT := IsOraclePPTOn
    (encHandlerCall (encPPTParam 2) (encFinite (exported D external).Channel) encBits)
    (encProd encBits encBits) (fun x => qWordHandleDep
      (explicitMachine I sid d draw) (imported D sid external) (exported D external)
      (importedLend D sid external) (exportedLend D external)
      (own I sid) (explicitCodec I D sid T tail d draw fallback) x.1 x.2.1 x.2.2)

omit [∀ k, Nonempty (F k).Table] [∀ k, Nonempty (F k).Seed] [∀ k, Nonempty (F k).OutSeed]
  [∀ k, Nonempty {Δ : (F k).L // (F k).π Δ = 1}] [∀ k, Nonempty (F k).Salt]
  [∀ k, Nonempty (F k).Offset] [∀ k, Nonempty (F k).OutSalt] in
theorem explicit_bound (w : WidthFields F T D I.hide tail) :
    PolyBounded (fun p : PPTParam 2 => (encPPTParam 2 p).length)
      (fun p => (SimQPT.codeAt (F p.secParam) (T p.secParam) (D p.secParam) (tail p.secParam) p.corrupted).width) :=
  SimQPT.stateWidth_poly I D T tail w

def explicitCertificate (w : WidthFields F T D I.hide tail) (v : FieldImages F T D I.hide tail)
    (hd : ∀ C, ComputableInPolyTime (fun k => word (SimQPT.stateCode I D sid T tail k C) (fallback k C)) encUnary encBits)
    (init : SimQPT.InitPPT I D sid T tail draw fallback)
    (handle : ExplicitHandlePPT I D sid T tail d draw fallback external) :
    ExplicitCert I D sid d draw external where
  codec := explicitCodec I D sid T tail d draw fallback
  own := own I sid
  init := explicit_init_ppt I D sid T tail d draw fallback init
  handle := handle
  normalize := (SimQPT.normalize_state I D sid T tail draw fallback w v hd).of_enc_eq
    fun x => congrArg encBits (explicit_normalizes I D sid T tail d draw fallback x.1.secParam x.1.corrupted x.2)
  lendCard := SimQPT.lendCard D external
  growth := fun _ _ => 0
  growth_poly := PolyBounded.const 0
  preserve := fun p q s r hr => by
    rw [qWordHandleDep,qWordHandle,OracleComp.mem_supportWith_map_iff] at hr
    obtain ⟨x,_,rfl⟩ := hr
    simp only [explicit_codec_width,Nat.add_zero,le_refl]
  elementary := explicit_machine_elementary I sid d draw

end QromOT.BatchOT.Global.SimQPTExplicit
