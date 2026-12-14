import QromOT.Efficiency.Simulator.Validity
import QromOT.Efficiency.Execution.Samplers

/-! # Resampled simulator family with unchanged native activations -/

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

abbrev Native (k : ℕ) := CertifiedProfile.controller I sid k

abbrev NativeState (k : ℕ) (C : Finset (Fin 2)) :=
  (((Native I sid k).machine k C).State)

variable (draw : CertifiedProfile.Samplers I sid)

/-- The lemma uses the actual resampled deployment controller. Its private
activation is definitionally the original stamped activation. -/
abbrev machine (k : ℕ) (C : Finset (Fin 2)) :=
  (Quantum.GlobalPort.routeAccess (CertifiedProfile.sampledController I sid draw k)) k C

theorem machine_eq (k : ℕ) (C : Finset (Fin 2)) :
    machine I sid draw k C =
      { (Quantum.GlobalPort.routeAccess (Native I sid k)) k C with init := draw.simulator k k C } := rfl

variable (fallback : ∀ k C, NativeState I sid k C)

abbrev stateCode k C := nativeCode (F k) (T k) (D k) sid (I.enc k) (I.key k) (I.cfg k) (tail k) k C

def codec : DepQStateCodec (machine I sid draw) :=
  fun k C => wordCodec (stateCode I D sid T tail k C) (fallback k C)

def own (k : ℕ) : WirePos ((Native I sid k).Reg k) :=
  ⟨Fin.val, Fin.val_injective⟩

@[simp] theorem codec_length (k : ℕ) (C : Finset (Fin 2)) (s : (machine I sid draw k C).State) :
    ((codec I D sid T tail draw fallback k C).enc s).length =
      (codeAt (F k) (T k) (D k) (tail k) C).width :=
  wordCodec_width _ _ _

/-- The private simulator codec grows by zero on every activation because
each corruption's state has a fixed width. -/
theorem preserve_fixed {AQ AR : ℕ → Type} {LA : (k : ℕ) → ℕ → AQ k → Type}
    (external : Computational.Presentation (fun k => LA k k) (fun k => netSpec (AQ k) (AR k)))
    (p : PPTParam 2) (q : (realRouted F D external).words.Channel × List Bool)
    (s : (machine I sid draw p.secParam p.corrupted).State) (r : List Bool × List Bool)
    (hr : r ∈ OracleComp.support (qWordHandleDep (machine I sid draw)
      ((CertifiedNetworkIdeal.idealRouted F D sid external).words.sum (CertifiedSetupWords.words F sid))
      (realRouted F D external).words
      (lendSum (CertifiedNetworkIdeal.idealRouted F D sid external).lend (CertifiedSetupWords.presentation F sid).lend)
      (realRouted F D external).lend (own I sid) (codec I D sid T tail draw fallback) p q
      ((codec I D sid T tail draw fallback p.secParam p.corrupted).enc s))) :
    r.2.length ≤ ((codec I D sid T tail draw fallback p.secParam p.corrupted).enc s).length := by
  rw [qWordHandleDep, qWordHandle, OracleComp.mem_supportWith_map_iff] at hr
  obtain ⟨x,_,rfl⟩ := hr
  rw [codec_length, codec_length]

omit [∀ k, Nonempty (F k).Table] [∀ k, Nonempty (F k).Seed] [∀ k, Nonempty (F k).OutSeed]
  [∀ k, Nonempty {Δ : (F k).L // (F k).π Δ = 1}]
  [∀ k, Nonempty (F k).Salt] [∀ k, Nonempty (F k).Offset] [∀ k, Nonempty (F k).OutSalt] in
theorem stateWidth_poly (w : WidthFields F T D I.hide tail) :
    PolyBounded (fun p : PPTParam 2 => (encPPTParam 2 p).length)
      (fun p => (codeAt (F p.secParam) (T p.secParam) (D p.secParam) (tail p.secParam) p.corrupted).width) := by
  have hk : ComputableInPolyTime (fun p : PPTParam 2 => p.secParam) (encPPTParam 2) encUnary := by
    fun_prop
  have hc : ComputableInPolyTime (fun p : PPTParam 2 => p.corrupted) (encPPTParam 2)
      (encFinite (Finset (Fin 2))) := by fun_prop
  have hw (C : Finset (Fin 2)) : ComputableInPolyTime
      (fun p : PPTParam 2 => (codeAt (F p.secParam) (T p.secParam) (D p.secParam) (tail p.secParam) C).width)
      (encPPTParam 2) encUnary := (width_codeAt w C).comp hk
  exact (ComputableInPolyTime.finite_cases hc hw).polyBounded

end QromOT.BatchOT.Global.SimQPT
