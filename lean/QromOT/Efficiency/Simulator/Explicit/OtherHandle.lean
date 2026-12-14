import QromOT.Efficiency.Simulator.Explicit.OtherActivation
import QromOT.Efficiency.Simulator.Explicit.ReceiverHandle

/-! # Dispatcher for the two remaining explicit simulator word handlers -/

noncomputable section
set_option backward.isDefEq.respectTransparency false
namespace QromOT.BatchOT.Global.SimQPTExplicit

open Cslib Cslib.Quantum Cslib.Probability Cslib.Crypto.Protocols.UC Cslib.Crypto.Protocols.UC.Quantum
open QromOT.BatchOT QromOT.BatchOTq SessionRouting CertifiedProfile CertifiedNetworkCodecs CertifiedNetworkPorts
open SimQPT HonestQPTState
open Turing.MultiTapeTM ComputableInPolyTime DepWordInterface

variable {Sid : Type} [Session Sid] [DecidableEq Sid] {F : ℕ → Params}
  [∀ k, Nonempty (F k).Table] [∀ k, Nonempty (F k).Seed] [∀ k, Nonempty (F k).OutSeed]
  [∀ k, Nonempty {Δ : (F k).L // (F k).π Δ = 1}]
  [∀ k, Nonempty (F k).Salt] [∀ k, Nonempty (F k).Offset] [∀ k, Nonempty (F k).OutSalt]
  (I : Instances F) (D : ∀ k, Fields (F k)) (sid : Sid)
  (T : ∀ k, TapeFields (F k)) (tail : ∀ k, BitCode (I.hide k).Tail)
  (d : ∀ k, Defaults (F k)) (draw : Samplers I sid) (fallback : ∀ k C, NativeState I sid k C)
  {AQ AR : ℕ → Type} {LA : (k : ℕ) → ℕ → AQ k → Type}
  (external : Computational.Presentation (fun k => LA k k) (fun k => netSpec (AQ k) (AR k)))

def roleParam (C : Finset (Fin 2)) (p : PPTParam 2) : PPTParam 2 :=
  ⟨p.secParam,p.replyBound,C⟩

theorem other_party (C : Finset (Fin 2)) (hC : C = ∅ ∨ C = {0})
    (k cap : ℕ) (req : (exported D external).Channel × List Bool) (s : List Bool)
    (q : Fin 2 × BatchInput (F k))
    (hq : (exported D external).decodeQuery k req.1 req.2 = .inl q) :
    explicitStep I D sid T tail d draw fallback external ⟨k,cap,C⟩ req s =
      pure ((exported D external).reply k (.inl q) (.inl none),
        (explicitCodec I D sid T tail d draw fallback k C).enc
          ((explicitCodec I D sid T tail d draw fallback k C).decode s)) := by
  unfold explicitStep qWordHandleDep qWordHandle
  dsimp only [DepWordInterface.atParam]
  generalize (exported D external).decodeQuery k req.1 req.2 = j at hq ⊢
  subst j
  let st := (explicitCodec I D sid T tail d draw fallback k C).decode s
  have h : (((explicitMachine I sid d draw k C).handle (.inl q)).run st) = pure (.inl none,st) := by
    rcases hC with rfl | rfl <;> rfl
  erw [h,qLowerWith_pure,map_pure]
  rfl

def otherScheduledWord (C : Finset (Fin 2)) (x : MailCall D external) :
    FunctionOracleComp (DeviceOperation ⊕ (imported D sid external).Channel) (List Bool × List Bool) :=
  let k := x.1.secParam
  let q := Sum.inr (scheduleOf D external x)
  let c := explicitCodec I D sid T tail d draw fallback k C
  let pos := WirePos.frame (own I sid k) ((realRouted F D external).card k q)
    (exportedLend D external k q)
  (fun (r,s) => ((exported D external).reply k q r,c.enc s)) <$>
    qLowerWith ((imported D sid external).atParam k) (importedLend D sid external k)
      pos x.1.replyBound (((explicitMachine I sid d draw k C).handle q).run (c.decode x.2.2))

theorem other_schedule (C : Finset (Fin 2)) (x : MailCall D external)
    (q : ReceiverRuntime.Schedule (F x.1.secParam))
    (hq : mailRequest D external x = .inr q) :
    explicitStep I D sid T tail d draw fallback external (roleParam C x.1) x.2.1 x.2.2 =
      otherScheduledWord I D sid T tail d draw fallback external C x := by
  have hs : scheduleOf D external x = q := by unfold scheduleOf; rw [hq]
  unfold explicitStep qWordHandleDep qWordHandle otherScheduledWord roleParam
  dsimp only [DepWordInterface.atParam]
  change _ = _
  rw [show (exported D external).decodeQuery x.1.secParam x.2.1.1 x.2.1.2 = .inr q from hq,hs]
  rfl

theorem explicit_other_handle_ppt (C : Finset (Fin 2)) (hC : C = ∅ ∨ C = {0})
    (w : WidthFields F T D I.hide tail) (v : FieldImages F T D I.hide tail)
    (defaultState : ∀ C, ComputableInPolyTime
      (fun k => word (stateCode I D sid T tail k C) (fallback k C)) encUnary encBits)
    (partyNone : ComputableInPolyTime (fun k => word (partyReply (F k) (D k)) none) encUnary encBits)
    (schedulePPT : IsOraclePPTOn (mailCallEnc D external) (encProd encBits encBits)
      (otherScheduledWord I D sid T tail d draw fallback external C)) :
    IsOraclePPTOn (mailCallEnc D external) (encProd encBits encBits)
      (fun x => explicitStep I D sid T tail d draw fallback external (roleParam C x.1) x.2.1 x.2.2) := by
  let X := MailCall D external
  let E := mailCallEnc D external
  have hk : ComputableInPolyTime (fun x : X => x.1.secParam) E encUnary := by
    unfold X E mailCallEnc encHandlerCall
    fun_prop
  have hm : ComputableInPolyTime (fun x : X => x.2.1.2.headD false) E encBool := by
    unfold X E mailCallEnc encHandlerCall
    exact (headD false).comp (by fun_prop)
  have hp : ComputableInPolyTime (roleParam C) (encPPTParam 2) (encPPTParam 2) := by
    unfold roleParam
    fun_prop
  have harg : ComputableInPolyTime (fun x : X => (roleParam C x.1,x.2.2))
      E (encProd (encPPTParam 2) encBits) := by
    unfold X E mailCallEnc encHandlerCall
    fun_prop
  have hn := (normalize_state I D sid T tail draw fallback w v defaultState).comp harg
  let party (x : X) :=
    (false :: word (partyReply (F x.1.secParam) (D x.1.secParam)) none,
      (codec I D sid T tail draw fallback x.1.secParam C).enc
        ((codec I D sid T tail draw fallback x.1.secParam C).decode x.2.2))
  have hc : ComputableInPolyTime party E (encProd encBits encBits) :=
    (bitsCons (const false) (partyNone.comp hk)).prod hn
  refine (IsOraclePPTOn.ite (condition := fun x : X => x.2.1.2.headD false = true) hm schedulePPT hc.isOraclePPTOn).of_eq fun x => ?_
  have hh := schedule_flag D external x
  cases h : mailRequest D external x with
  | inl q =>
    rw [h] at hh
    simp only [← hh, Sum.isRight, Bool.false_eq_true, ite_false]
    rw [roleParam,other_party I D sid T tail d draw fallback external C hC x.1.secParam x.1.replyBound x.2.1 x.2.2 q h,
      explicit_normalizes I D sid T tail d draw fallback]
    rfl
  | inr q =>
    rw [h] at hh
    simp only [← hh, Sum.isRight, ite_true]
    exact (other_schedule I D sid T tail d draw fallback external C x q h).symm

end QromOT.BatchOT.Global.SimQPTExplicit
