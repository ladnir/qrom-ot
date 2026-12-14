import QromOT.Efficiency.Simulator.Explicit.Codec
import QromOT.Efficiency.Simulator.Explicit.ReceiverStamp

/-! # Exact lowered word activation of the deployed explicit receiver -/

noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1100000
namespace QromOT.BatchOT.Global.SimQPTExplicit

open Cslib Cslib.Quantum Cslib.Probability Cslib.Crypto.Protocols.UC Cslib.Crypto.Protocols.UC.Quantum
open QromOT.BatchOTq CertifiedProfile CertifiedNetworkCodecs CertifiedNetworkPorts BasisGates CertifiedSimLower
open Turing.MultiTapeTM DepWordInterface
open SimQPT (imported exported importedLend exportedLend own lowerRuntime)
open HonestQPTState (TapeFields)

variable {Sid : Type} [Session Sid] [DecidableEq Sid] {F : ℕ → Params}
  [∀ k, Nonempty (F k).Table] [∀ k, Nonempty (F k).Seed] [∀ k, Nonempty (F k).OutSeed]
  [∀ k, Nonempty {Δ : (F k).L // (F k).π Δ = 1}]
  [∀ k, Nonempty (F k).Salt] [∀ k, Nonempty (F k).Offset] [∀ k, Nonempty (F k).OutSalt]
  (I : Instances F) (D : ∀ k, Fields (F k)) (sid : Sid)
  (T : ∀ k, TapeFields (F k)) (tail : ∀ k, BitCode (I.hide k).Tail)
  (d : ∀ k, Defaults (F k)) (draw : Samplers I sid) (fallback : ∀ k C, SimQPT.NativeState I sid k C)

theorem receiver_state (k : ℕ) :
    (explicitMachine I sid d draw k {1}).State = ReceiverRuntime.Memory (F k) := by
  exact congrArg QMachine.State (explicit_receiver_routed sid (I.enc k) (I.key k) (I.cfg k) (I.hide k) (d k) k)

private theorem handle_cast {W J K : Type} {L R : J → Type} {LL RR : K → Type}
    (M N : QMachine W L R LL RR) (h : M = N) (q : K) (s : N.State) :
    (M.handle q).run (cast (congrArg QMachine.State h).symm s) =
      (fun x => (x.1,cast (congrArg QMachine.State h).symm x.2)) <$> (N.handle q).run s := by
  subst M
  exact (id_map _).symm

theorem explicit_receiver_handle (k : ℕ) (q : ReceiverRuntime.Schedule (F k))
    (s : ReceiverRuntime.Memory (F k)) :
    (((explicitMachine I sid d draw k {1}).handle (.inr q)).run
      (cast (receiver_state I sid d draw k).symm s)) =
      (fun x => (Sum.inr x.1,cast (receiver_state I sid d draw k).symm x.2)) <$>
        ProbOracleComp.simulate (replace load) (SimQPT.stampedRuntime sid {1} (receiverSchedule (d k) sid (I.enc k) q s)) := by
  change (((Quantum.GlobalPort.routeAccess (explicitController I sid d k)) k {1}).handle (.inr q)).run _ = _
  rw [handle_cast _ _ (explicit_receiver_routed sid (I.enc k) (I.key k) (I.cfg k) (I.hide k) (d k) k),
    explicit_receiver_stamp,Functor.map_map]

variable {AQ AR : ℕ → Type} {LA : (k : ℕ) → ℕ → AQ k → Type}
  (external : Computational.Presentation (fun k => LA k k) (fun k => netSpec (AQ k) (AR k)))

abbrev explicitStep :=
  qWordHandleDep (explicitMachine I sid d draw) (imported D sid external) (exported D external)
    (importedLend D sid external) (exportedLend D external) (own I sid)
    (explicitCodec I D sid T tail d draw fallback)

theorem explicit_receiver_step (k cap : ℕ) (req : (exported D external).Channel × List Bool) (s : List Bool)
    (q : ReceiverRuntime.Schedule (F k)) (hq : (exported D external).decodeQuery k req.1 req.2 = .inr q) :
    explicitStep I D sid T tail d draw fallback external ⟨k,cap,{1}⟩ req s =
      let codec := explicitCodec I D sid T tail d draw fallback k {1}
      let se := receiver_state I sid d draw k
      let st := cast se (codec.decode s)
      let pos := WirePos.frame (own I sid k) ((realRouted F D external).card k (.inr q))
        (exportedLend D external k (.inr q))
      (fun x => ((exported D external).reply k (.inr q) (.inr x.1), codec.enc (cast se.symm x.2))) <$>
        lowerRuntime sid ((imported D sid external).atParam k) (importedLend D sid external k)
          pos cap (receiverSchedule (d k) sid (I.enc k) q st) := by
  unfold explicitStep qWordHandleDep qWordHandle
  dsimp only [DepWordInterface.atParam]
  generalize (exported D external).decodeQuery k req.1 req.2 = j at hq ⊢
  subst j
  let st := (explicitCodec I D sid T tail d draw fallback k {1}).decode s
  have h := explicit_receiver_handle I sid d draw k q (cast (receiver_state I sid d draw k) st)
  simp only [cast_eq] at h
  change (fun x => _) <$> qLowerWith _ _ _ _ (((explicitMachine I sid d draw k {1}).handle (.inr q)).run st) = _
  rw [h, qLowerWith_map, Functor.map_map]
  rfl

end QromOT.BatchOT.Global.SimQPTExplicit
