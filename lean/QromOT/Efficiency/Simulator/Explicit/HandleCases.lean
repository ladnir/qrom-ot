import QromOT.Efficiency.Simulator.Explicit.FullHandle
import QromOT.Efficiency.Simulator.Explicit.Certificate

/-! # Fixed corruption dispatch for the explicit word controller -/

noncomputable section
set_option backward.isDefEq.respectTransparency false
namespace QromOT.BatchOT.Global.SimQPTExplicit

open Cslib Cslib.Quantum Cslib.Probability Cslib.Crypto.Protocols.UC Cslib.Crypto.Protocols.UC.Quantum
open QromOT.BatchOTq CertifiedProfile CertifiedNetworkCodecs CertifiedNetworkPorts
open Turing.MultiTapeTM ComputableInPolyTime DepWordInterface
open HonestQPTState (TapeFields)
open SimQPT (MailCall mailCallEnc)

variable {Sid : Type} [Session Sid] [DecidableEq Sid] {F : ℕ → Params}
  [∀ k, Nonempty (F k).Table] [∀ k, Nonempty (F k).Seed] [∀ k, Nonempty (F k).OutSeed]
  [∀ k, Nonempty {Δ : (F k).L // (F k).π Δ = 1}]
  [∀ k, Nonempty (F k).Salt] [∀ k, Nonempty (F k).Offset] [∀ k, Nonempty (F k).OutSalt]
  (I : Instances F) (D : ∀ k, Fields (F k)) (sid : Sid)
  (T : ∀ k, TapeFields (F k)) (tail : ∀ k, BitCode (I.hide k).Tail)
  (d : ∀ k, Defaults (F k)) (draw : Samplers I sid) (fallback : ∀ k C, SimQPT.NativeState I sid k C)
  {AQ AR : ℕ → Type} {LA : (k : ℕ) → ℕ → AQ k → Type}
  (external : Computational.Presentation (fun k => LA k k) (fun k => netSpec (AQ k) (AR k)))

abbrev branchPPT (C : Finset (Fin 2)) :=
  IsOraclePPTOn (mailCallEnc D external) (encProd encBits encBits)
    (fun x => explicitStep I D sid T tail d draw fallback external {x.1 with corrupted := C} x.2.1 x.2.2)

theorem explicit_handle_from_cases
    (h : branchPPT I D sid T tail d draw fallback external ∅)
    (sender : branchPPT I D sid T tail d draw fallback external {0})
    (receiver : branchPPT I D sid T tail d draw fallback external {1})
    (full : branchPPT I D sid T tail d draw fallback external Finset.univ) :
    ExplicitHandlePPT I D sid T tail d draw fallback external := by
  have cases : ∀ C : Finset (Fin 2), C = ∅ ∨ C = {0} ∨ C = {1} ∨ C = Finset.univ := by decide
  have hc (C : Finset (Fin 2)) : branchPPT I D sid T tail d draw fallback external C := by
    rcases cases C with rfl | rfl | rfl | rfl
    · exact h
    · exact sender
    · exact receiver
    · exact full
  have htag : ComputableInPolyTime (fun x : MailCall D external => x.1.corrupted)
      (mailCallEnc D external) (encFinite (Finset (Fin 2))) := by
    unfold mailCallEnc encHandlerCall
    fun_prop
  refine (IsOraclePPTOn.finite_cases htag hc).of_eq ?_
  rintro ⟨⟨k,cap,C⟩,q,s⟩
  rfl

end QromOT.BatchOT.Global.SimQPTExplicit
