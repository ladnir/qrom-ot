import QromOT.Efficiency.Simulator.Explicit.Resampled
import QromOT.Efficiency.Simulator.Explicit.Transport
import QromOT.Efficiency.Simulator.InitAssemble

/-! # Word-codec and initializer witnesses for the explicit resampled controller -/

noncomputable section
set_option backward.isDefEq.respectTransparency false
namespace QromOT.BatchOT.Global.SimQPTExplicit

open Cslib Cslib.Crypto.Protocols.UC Cslib.Crypto.Protocols.UC.Quantum
open Cslib.Probability QromOT.BatchOTq CertifiedProfile CertifiedNetworkCodecs CertifiedNetworkPorts
open HonestQPTState (TapeFields)
open Turing.MultiTapeTM

variable {Sid : Type} [Session Sid] [DecidableEq Sid] {F : ℕ → Params}
  [∀ k, Nonempty (F k).Table] [∀ k, Nonempty (F k).Seed] [∀ k, Nonempty (F k).OutSeed]
  [∀ k, Nonempty {Δ : (F k).L // (F k).π Δ = 1}]
  [∀ k, Nonempty (F k).Salt] [∀ k, Nonempty (F k).Offset] [∀ k, Nonempty (F k).OutSalt]
  (I : Instances F) (D : ∀ k, Fields (F k)) (sid : Sid)
  (T : ∀ k, TapeFields (F k)) (tail : ∀ k, BitCode (I.hide k).Tail)
  (d : ∀ k, Defaults (F k)) (draw : Samplers I sid)
  (fallback : ∀ k C, SimQPT.NativeState I sid k C)

def explicitCodec : DepQStateCodec (explicitMachine I sid d draw) :=
  fun k C => transportCodec (SimQPT.codec I D sid T tail draw fallback k C)
    (Equiv.cast (state_eq I sid d k k C))

theorem explicit_normalizes (k : ℕ) (C : Finset (Fin 2)) (v : List Bool) :
    (explicitCodec I D sid T tail d draw fallback k C).enc
      ((explicitCodec I D sid T tail d draw fallback k C).decode v) =
    (SimQPT.codec I D sid T tail draw fallback k C).enc
      ((SimQPT.codec I D sid T tail draw fallback k C).decode v) :=
  transportCodec_normalize _ _ _

theorem explicit_encoded_init (k : ℕ) (C : Finset (Fin 2)) :
    (explicitCodec I D sid T tail d draw fallback k C).enc <$> (explicitMachine I sid d draw k C).init =
    (SimQPT.codec I D sid T tail draw fallback k C).enc <$> draw.simulator k k C :=
  transportCodec_init _ _ _

theorem explicit_init_ppt (h : SimQPT.InitPPT I D sid T tail draw fallback) :
    IsPPTOn (encPPTParam 2) encBits
      (fun p => (explicitCodec I D sid T tail d draw fallback p.secParam p.corrupted).enc <$>
        (explicitMachine I sid d draw p.secParam p.corrupted).init) := by
  have he : (fun p : PPTParam 2 =>
      (explicitCodec I D sid T tail d draw fallback p.secParam p.corrupted).enc <$>
        (explicitMachine I sid d draw p.secParam p.corrupted).init) =
      (fun p : PPTParam 2 => (SimQPT.codec I D sid T tail draw fallback p.secParam p.corrupted).enc <$>
        draw.simulator p.secParam p.secParam p.corrupted) :=
    funext fun p => explicit_encoded_init I D sid T tail d draw fallback p.secParam p.corrupted
  rw [he]
  exact h

theorem explicit_codec_width (k : ℕ) (C : Finset (Fin 2)) (s : (explicitMachine I sid d draw k C).State) :
    ((explicitCodec I D sid T tail d draw fallback k C).enc s).length =
      (SimQPT.codeAt (F k) (T k) (D k) (tail k) C).width :=
  SimQPT.codec_length I D sid T tail draw fallback k C ((Equiv.cast (state_eq I sid d k k C)).symm s)

end QromOT.BatchOT.Global.SimQPTExplicit
