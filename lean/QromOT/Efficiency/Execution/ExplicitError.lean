import QromOT.Efficiency.Simulator.Explicit.Exec
import QromOT.Efficiency.Simulator.Explicit.Attach
import QromOT.Efficiency.Honest.SeedBridgeSampled
import QromOT.Efficiency.Honest.Certificate

/-! # Replacing both noncomputable defaults and charging the one-time draws -/

noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 3500000
namespace QromOT.BatchOT.Global.CertifiedProfile

open Cslib Cslib.Quantum Cslib.Crypto Cslib.Crypto.Protocols.UC Cslib.Crypto.Protocols.UC.Quantum
open Cslib.Crypto.Protocols.UC.Quantum.Computational
open QromOT.BatchOTq AuthenticatedLayout CertifiedNetworkPorts CertifiedNetworkBounds
open QromOT.BatchOT.CertifiedHash
open CertifiedSender (KeyReplyPort Implementation)
open Turing.MultiTapeTM DepWordInterface Cslib.Probability
open CertifiedResample


variable {Sid : Type} [Session Sid] [DecidableEq Sid] {F : ℕ → Params}
  [∀ k, Nonempty (F k).Table] [∀ k, Nonempty (F k).Seed] [∀ k, Nonempty (F k).OutSeed]
  [∀ k, Nonempty {Δ : (F k).L // (F k).π Δ = 1}]
  [∀ k, Nonempty (F k).Salt] [∀ k, Nonempty (F k).Offset] [∀ k, Nonempty (F k).OutSalt]



variable (I : Instances F) (D : ∀ k, CertifiedNetworkCodecs.Fields (F k))
    (sid : Sid) {AQ AR : ℕ → Type} {LA : (k : ℕ) → ℕ → AQ k → Type}
    (external : Presentation (fun k => LA k k) (fun k => netSpec (AQ k) (AR k)))
    (A : Computational.Global.Adversary (CertifiedSetupWords.deployment F sid)
      (boundary (LA := LA) F D external) (realNetwork F))
open SimQPTExplicit
open HonestQPTFamily (Data)
variable (d : ∀ k, SimQPTExplicit.Defaults (F k)) (draw : Samplers I sid)

theorem explicit_ideal_error (C : Finset (Fin 2)) (Z : Computational.Global.Tester
    (CertifiedSetupWords.deployment F sid) (boundary (LA := LA) F D external) C)
    (k : ℕ) (z : List Bool) :
    Game.advantage
      (Computational.Global.run (CertifiedSetupWords.setup F sid) (ideal D sid (LA := LA) external)
        (sim I D sid external A) C Z k z)
      (Computational.Global.run (CertifiedSetupWords.setup F sid) (ideal D sid (LA := LA) external)
        (attached I D sid d draw external A) C Z k z) ≤ draw.simError k := by
  change Game.advantage
    (Quantum.GlobalPort.exec (nativeSetup (F k) Sid) (AuthenticatedForward.protocol sid)
      (CertifiedSimLowerController.simulator sid (I.enc k) (I.key k) (I.cfg k) (I.hide k) (A k)) C (Z k) k z)
    (Quantum.GlobalPort.exec (nativeSetup (F k) Sid) (AuthenticatedForward.protocol sid)
      (AuthenticatedAbsorb.compSim (A k) (explicitSampledController I sid d draw k)) C (Z k) k z) ≤ _
  rw [CertifiedSimLowerAll.exec_eq, ← SimQPTExplicit.exec_eq sid (I.enc k) (I.key k) (I.cfg k)
    (I.hide k) (d k) (A k) C (Z k) k z]
  rw [AuthenticatedAbsorb.exec_compSim, AuthenticatedAbsorb.exec_compSim]
  exact simulator_shift _ _ (explicitController I sid d k) _ _ _ _ _
    (explicit_init_close I sid d draw k C)


open QromOT.BatchOT Programmable ReceiverReal

structure Tapes (B : Data F) where
  enc : B.enc = I.enc
  key : B.key = I.key
  εS : ℕ → NNReal
  εR : ℕ → NNReal
  smallS : Negligible εS
  smallR : Negligible εR
  send : ∀ k, CloseTo (sendCoinsS (F k) (I.enc k)).eval (B.sendDraw k).eval (εS k)
  recv : ∀ k, CloseTo (recvCoinsS (F k) (I.key k)).eval (B.recvDraw k).eval (εR k)

variable (B : Data F)

def explicitReal : Computational.Global.Family (CertifiedSetupWords.deployment F sid)
    (boundary (LA := LA) F D external) (realNetwork F) where
  reg k _ := ReceiverReal.Reg (F k) Sid
  protocol k := HonestQPTSeed.sampled sid (B.enc k) (B.key k)
    (B.seed k) (B.table k) (B.sendDraw k) (B.recvDraw k)

theorem explicit_real_error (b : Tapes I B)
    (C : Finset (Fin 2)) (Z : Computational.Global.Tester
    (CertifiedSetupWords.deployment F sid) (boundary (LA := LA) F D external) C)
    (k : ℕ) (z : List Bool) :
    Game.advantage
      (Computational.Global.run (CertifiedSetupWords.setup F sid) (real I D sid (LA := LA) external)
        A C Z k z)
      (Computational.Global.run (CertifiedSetupWords.setup F sid) (explicitReal D sid (LA := LA) external B)
        A C Z k z) ≤ b.εS k + b.εR k := by
  unfold Computational.Global.run explicitReal
  rw [b.enc,b.key]
  exact HonestQPTSeedBridge.exec_sampled_bound sid (I.enc k) (I.key k)
    (B.seed k) (B.table k) (B.defaultRecv k) (B.sendDraw k) (B.recvDraw k)
    (b.send k) (b.recv k) (A k) C (Z k) k z

end QromOT.BatchOT.Global.CertifiedProfile
