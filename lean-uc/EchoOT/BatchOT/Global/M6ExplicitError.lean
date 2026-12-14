import EchoOT.BatchOT.Global.M6SimQPTExplicitExec
import EchoOT.BatchOT.Global.M6SimQPTExplicitAttach
import EchoOT.BatchOT.Global.M6HonestQPTSeedBridgeSampled
import EchoOT.BatchOT.Global.M6HonestQPTCertificate

/-! # Replacing both noncomputable defaults and charging the one-time draws -/

noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 3500000
namespace EchoOT.BatchOT.Global.M6Profile

open Cslib Cslib.Quantum Cslib.Crypto Cslib.Crypto.Protocols.UC Cslib.Crypto.Protocols.UC.Quantum
open Cslib.Crypto.Protocols.UC.Quantum.Computational
open EchoOT.BatchOTq AuthenticatedLayout M6NetworkPorts M6NetworkBounds
open EchoOT.BatchOT.M6Hash
open M6Sender (KeyReplyPort Implementation)
open Turing.MultiTapeTM DepWordInterface Cslib.Probability
open M6Resample


variable {Sid : Type} [Session Sid] [DecidableEq Sid] {F : ℕ → Params}
  [∀ k, Nonempty (F k).Table] [∀ k, Nonempty (F k).Seed] [∀ k, Nonempty (F k).OutSeed]
  [∀ k, Nonempty {Δ : (F k).L // (F k).π Δ = 1}]
  [∀ k, Nonempty (F k).Salt] [∀ k, Nonempty (F k).Offset] [∀ k, Nonempty (F k).OutSalt]



variable (I : Instances F) (D : ∀ k, M6NetworkCodecs.Fields (F k))
    (sid : Sid) {AQ AR : ℕ → Type} {LA : (k : ℕ) → ℕ → AQ k → Type}
    (external : Presentation (fun k => LA k k) (fun k => netSpec (AQ k) (AR k)))
    (A : Computational.Global.Adversary (M6SetupWords.deployment F sid)
      (boundary (LA := LA) F D external) (realNetwork F))
open M6SimQPTExplicit
open M6HonestQPTFamily (Data)
variable (d : ∀ k, M6SimQPTExplicit.Defaults (F k)) (draw : Samplers I sid)

theorem explicit_ideal_error (C : Finset (Fin 2)) (Z : Computational.Global.Tester
    (M6SetupWords.deployment F sid) (boundary (LA := LA) F D external) C)
    (k : ℕ) (z : List Bool) :
    Game.advantage
      (Computational.Global.run (M6SetupWords.setup F sid) (ideal D sid (LA := LA) external)
        (sim I D sid external A) C Z k z)
      (Computational.Global.run (M6SetupWords.setup F sid) (ideal D sid (LA := LA) external)
        (attached I D sid d draw external A) C Z k z) ≤ draw.simError k := by
  change Game.advantage
    (Quantum.GlobalPort.exec (nativeSetup (F k) Sid) (AuthenticatedForward.protocol sid)
      (M6SimLowerController.simulator sid (I.enc k) (I.key k) (I.cfg k) (I.hide k) (A k)) C (Z k) k z)
    (Quantum.GlobalPort.exec (nativeSetup (F k) Sid) (AuthenticatedForward.protocol sid)
      (AuthenticatedAbsorb.compSim (A k) (explicitSampledController I sid d draw k)) C (Z k) k z) ≤ _
  rw [M6SimLowerAll.exec_eq, ← M6SimQPTExplicit.exec_eq sid (I.enc k) (I.key k) (I.cfg k)
    (I.hide k) (d k) (A k) C (Z k) k z]
  rw [AuthenticatedAbsorb.exec_compSim, AuthenticatedAbsorb.exec_compSim]
  exact simulator_shift _ _ (explicitController I sid d k) _ _ _ _ _
    (explicit_init_close I sid d draw k C)


open EchoOT.BatchOT Programmable ReceiverReal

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

def explicitReal : Computational.Global.Family (M6SetupWords.deployment F sid)
    (boundary (LA := LA) F D external) (realNetwork F) where
  reg k _ := ReceiverReal.Reg (F k) Sid
  protocol k := M6HonestQPTSeed.sampled sid (B.enc k) (B.key k)
    (B.seed k) (B.table k) (B.sendDraw k) (B.recvDraw k)

theorem explicit_real_error (b : Tapes I B)
    (C : Finset (Fin 2)) (Z : Computational.Global.Tester
    (M6SetupWords.deployment F sid) (boundary (LA := LA) F D external) C)
    (k : ℕ) (z : List Bool) :
    Game.advantage
      (Computational.Global.run (M6SetupWords.setup F sid) (real I D sid (LA := LA) external)
        A C Z k z)
      (Computational.Global.run (M6SetupWords.setup F sid) (explicitReal D sid (LA := LA) external B)
        A C Z k z) ≤ b.εS k + b.εR k := by
  unfold Computational.Global.run explicitReal
  rw [b.enc,b.key]
  exact M6HonestQPTSeedBridge.exec_sampled_bound sid (I.enc k) (I.key k)
    (B.seed k) (B.table k) (B.defaultRecv k) (B.sendDraw k) (B.recvDraw k)
    (b.send k) (b.recv k) (A k) C (Z k) k z

end EchoOT.BatchOT.Global.M6Profile
