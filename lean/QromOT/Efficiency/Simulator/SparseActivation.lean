import QromOT.Efficiency.Simulator.SparseStamp

/-! # Sparse schedule at the actual sampled simulator word-activation boundary -/

noncomputable section
set_option backward.isDefEq.respectTransparency false
namespace QromOT.BatchOT.Global.SimQPT

open Cslib Cslib.Quantum Cslib.Probability Cslib.Crypto.Protocols.UC Cslib.Crypto.Protocols.UC.Quantum
open QromOT.BatchOTq CertifiedProfile CertifiedNetworkCodecs CertifiedNetworkPorts BasisGates CertifiedSimLower
open Turing.MultiTapeTM DepWordInterface
open HonestQPTState (TapeFields)

variable {Sid : Type} [Session Sid] [DecidableEq Sid] {F : ℕ → Params}
  [∀ k, Nonempty (F k).Table] [∀ k, Nonempty (F k).Seed] [∀ k, Nonempty (F k).OutSeed]
  [∀ k, Nonempty {Δ : (F k).L // (F k).π Δ = 1}]
  [∀ k, Nonempty (F k).Salt] [∀ k, Nonempty (F k).Offset] [∀ k, Nonempty (F k).OutSalt]
  (I : Instances F) (D : ∀ k, Fields (F k)) (sid : Sid)
  (T : ∀ k, TapeFields (F k)) (tail : ∀ k, BitCode (I.hide k).Tail)
  (draw : Samplers I sid) (fallback : ∀ k C, NativeState I sid k C)
  {AQ AR : ℕ → Type} {LA : (k : ℕ) → ℕ → AQ k → Type}
  (external : Computational.Presentation (fun k => LA k k) (fun k => netSpec (AQ k) (AR k)))

theorem receiver_word_source (p : PPTParam 2) (hp : p.corrupted = {1})
    (req : (exported D external).Channel × List Bool) (s : List Bool)
    (q : ReceiverRuntime.Schedule (F p.secParam))
    (hq : (exported D external).decodeQuery p.secParam req.1 req.2 = .inr q) :
    Step I D sid T tail draw fallback external p req s =
      let k := p.secParam
      let old := (codec I D sid T tail draw fallback k p.corrupted).decode s
      let localState : (machine I sid draw k {1}).State = ReceiverRuntime.Memory (F k) :=
        congrArg QMachine.State (receiver_routed_eq I sid k)
      let se := (congrArg (fun C => (machine I sid draw k C).State) hp).trans localState
      let state := cast se old
      let pos := WirePos.frame (own I sid k) ((realRouted F D external).card k (.inr q))
        (exportedLend D external k (.inr q))
      (fun x => ((exported D external).reply k (.inr q) (.inr x.1),
        (codec I D sid T tail draw fallback k p.corrupted).enc (cast se.symm x.2))) <$>
        qLowerWith ((imported D sid external).atParam k) (importedLend D sid external k) pos p.replyBound
          (ProbOracleComp.simulate (replace load) (stampedRuntime sid {1} (sourceSchedule sid (I.enc k) q state))) := by
  obtain ⟨k,cap,C⟩ := p
  change C = {1} at hp
  subst C
  unfold Step qWordHandleDep qWordHandle
  dsimp only [DepWordInterface.atParam]
  generalize (exported D external).decodeQuery k req.1 req.2 = j at hq ⊢
  subst j
  let st := (codec I D sid T tail draw fallback k {1}).decode s
  let e := congrArg QMachine.State (receiver_routed_eq I sid k)
  have h := sampled_receiver_schedule I sid draw k q (cast e st)
  simp only [cast_eq] at h
  change (fun x => _) <$> qLowerWith _ _ _ _ (((machine I sid draw k {1}).handle (.inr q)).run st) = _
  rw [h, qLowerWith_map, Functor.map_map]
  rfl

end QromOT.BatchOT.Global.SimQPT
