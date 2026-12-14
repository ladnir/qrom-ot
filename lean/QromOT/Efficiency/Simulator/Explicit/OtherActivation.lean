import QromOT.Efficiency.Simulator.Explicit.OtherStamp

/-! # Sparse schedule at the actual sampled simulator word-activation boundary -/

noncomputable section
set_option backward.isDefEq.respectTransparency false
namespace QromOT.BatchOT.Global.SimQPTExplicit

open Cslib Cslib.Quantum Cslib.Probability Cslib.Crypto.Protocols.UC Cslib.Crypto.Protocols.UC.Quantum
open QromOT.BatchOTq CertifiedProfile CertifiedNetworkCodecs CertifiedNetworkPorts BasisGates CertifiedSimLower
open Turing.MultiTapeTM DepWordInterface
open HonestQPTState (TapeFields)
open SimQPT (imported exported importedLend exportedLend own NativeState)

variable {Sid : Type} [Session Sid] [DecidableEq Sid] {F : ℕ → Params}
  [∀ k, Nonempty (F k).Table] [∀ k, Nonempty (F k).Seed] [∀ k, Nonempty (F k).OutSeed]
  [∀ k, Nonempty {Δ : (F k).L // (F k).π Δ = 1}]
  [∀ k, Nonempty (F k).Salt] [∀ k, Nonempty (F k).Offset] [∀ k, Nonempty (F k).OutSalt]
  (I : Instances F) (D : ∀ k, Fields (F k)) (sid : Sid)
  (T : ∀ k, TapeFields (F k)) (tail : ∀ k, BitCode (I.hide k).Tail)
  (d : ∀ k, Defaults (F k)) (draw : Samplers I sid) (fallback : ∀ k C, NativeState I sid k C)
  {AQ AR : ℕ → Type} {LA : (k : ℕ) → ℕ → AQ k → Type}
  (external : Computational.Presentation (fun k => LA k k) (fun k => netSpec (AQ k) (AR k)))

private theorem handle_cast {W J K : Type} {L R : J → Type} {LL RR : K → Type}
    (M N : QMachine W L R LL RR) (h : M = N) (q : K) (s : N.State) :
    (M.handle q).run (cast (congrArg QMachine.State h).symm s) =
      (fun x => (x.1,cast (congrArg QMachine.State h).symm x.2)) <$> (N.handle q).run s := by
  subst M
  exact (id_map _).symm

theorem explicit_sender_word_source (p : PPTParam 2) (hp : p.corrupted = {0})
    (req : (exported D external).Channel × List Bool) (s : List Bool)
    (q : ReceiverRuntime.Schedule (F p.secParam))
    (hq : (exported D external).decodeQuery p.secParam req.1 req.2 = .inr q) :
    explicitStep I D sid T tail d draw fallback external p req s =
      let k := p.secParam
      let old := (explicitCodec I D sid T tail d draw fallback k p.corrupted).decode s
      let localState : (explicitMachine I sid d draw k {0}).State = SenderRuntime.Memory (F k) :=
        congrArg QMachine.State (explicit_sender_routed I sid d k)
      let se := (congrArg (fun C => (explicitMachine I sid d draw k C).State) hp).trans localState
      let state := cast se old
      let pos := WirePos.frame (own I sid k) ((realRouted F D external).card k (.inr q))
        (exportedLend D external k (.inr q))
      (fun x => ((exported D external).reply k (.inr q) (.inr x.1),
        (explicitCodec I D sid T tail d draw fallback k p.corrupted).enc (cast se.symm x.2))) <$>
        qLowerWith ((imported D sid external).atParam k) (importedLend D sid external k) pos p.replyBound
          (ProbOracleComp.simulate (replace load) (ProbOracleComp.simulate (Quantum.GlobalPort.stamp (AuthenticatedForward.Access sid {0}))
            (ProbOracleComp.simulate (AuthSender.redirect sid {0}) (senderSchedule (d k) sid (I.cfg k) q state)))) := by
  obtain ⟨k,cap,C⟩ := p
  change C = {0} at hp
  subst C
  unfold explicitStep qWordHandleDep qWordHandle
  dsimp only [DepWordInterface.atParam]
  generalize (exported D external).decodeQuery k req.1 req.2 = j at hq ⊢
  subst j
  let st := (explicitCodec I D sid T tail d draw fallback k {0}).decode s
  let e := congrArg QMachine.State (explicit_sender_routed I sid d k)
  change (fun x => _) <$> qLowerWith _ _ _ _
    ((((Quantum.GlobalPort.routeAccess (explicitController I sid d k)) k {0}).handle (.inr q)).run st) = _
  have h := handle_cast _ _ (explicit_sender_routed I sid d k) (.inr q) (cast e st)
  simp only [cast_eq] at h
  rw [h, explicit_sender_stamp]
  simp only [qLowerWith_map,Functor.map_map]
  rfl

theorem explicit_passive_word_source (p : PPTParam 2) (hp : p.corrupted = ∅)
    (req : (exported D external).Channel × List Bool) (s : List Bool)
    (q : ReceiverRuntime.Schedule (F p.secParam))
    (hq : (exported D external).decodeQuery p.secParam req.1 req.2 = .inr q) :
    explicitStep I D sid T tail d draw fallback external p req s =
      let k := p.secParam
      let old := (explicitCodec I D sid T tail d draw fallback k p.corrupted).decode s
      let localState : (explicitMachine I sid d draw k ∅).State = PassiveRuntime.Memory (I.hide k) :=
        congrArg QMachine.State (explicit_passive_routed I sid d k)
      let se := (congrArg (fun C => (explicitMachine I sid d draw k C).State) hp).trans localState
      let state := cast se old
      let pos := WirePos.frame (own I sid k) ((realRouted F D external).card k (.inr q))
        (exportedLend D external k (.inr q))
      (fun x => ((exported D external).reply k (.inr q) (.inr x.1),
        (explicitCodec I D sid T tail d draw fallback k p.corrupted).enc (cast se.symm x.2))) <$>
        qLowerWith ((imported D sid external).atParam k) (importedLend D sid external k) pos p.replyBound
          (ProbOracleComp.simulate (replace load) (ProbOracleComp.simulate (Quantum.GlobalPort.stamp (AuthenticatedForward.Access sid ∅))
            (ProbOracleComp.simulate (AuthenticatedHonest.physical sid ∅) (passiveSchedule (d k) (I.hide k) q state)))) := by
  obtain ⟨k,cap,C⟩ := p
  change C = ∅ at hp
  subst C
  unfold explicitStep qWordHandleDep qWordHandle
  dsimp only [DepWordInterface.atParam]
  generalize (exported D external).decodeQuery k req.1 req.2 = j at hq ⊢
  subst j
  let st := (explicitCodec I D sid T tail d draw fallback k ∅).decode s
  let e := congrArg QMachine.State (explicit_passive_routed I sid d k)
  change (fun x => _) <$> qLowerWith _ _ _ _
    ((((Quantum.GlobalPort.routeAccess (explicitController I sid d k)) k ∅).handle (.inr q)).run st) = _
  have h := handle_cast _ _ (explicit_passive_routed I sid d k) (.inr q) (cast e st)
  simp only [cast_eq] at h
  rw [h, explicit_passive_stamp]
  simp only [qLowerWith_map,Functor.map_map]
  rfl

end QromOT.BatchOT.Global.SimQPTExplicit
