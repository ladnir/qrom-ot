import EchoOT.BatchOT.Global.M6HonestQPTSeedBridgeExec
import EchoOT.BatchOT.Global.M6Resample

/-! One-time statistical distance from the independent real initialization tapes. -/

noncomputable section
set_option backward.isDefEq.respectTransparency false
namespace EchoOT.BatchOT.Global.M6HonestQPTSeedBridge

open Cslib Cslib.Quantum Cslib.Crypto Cslib.Probability
open Cslib.Crypto.Protocols.UC Cslib.Crypto.Protocols.UC.Quantum
open EchoOT.BatchOT EchoOT.BatchOTq AuthenticatedLayout Programmable ReceiverReal
open Cslib.Crypto.Protocols.UC.GlobalPort (Inside outside)
open Cslib.Crypto.Protocols.UC.ProgrammableRO (Position)
open Cslib.Crypto.Protocols.UC.Quantum.ProgrammableRO (held)
open ReceiverRuntime (Schedule)
open M6HonestQPTInit (initAt initialSender initialBoth)
open scoped NNReal ENNReal

variable {P : Params}

theorem initAt_close (C : Finset (Fin 2)) {send send' : ProbComp (SendCoins P)}
    {recv recv' : ProbComp (RecvCoins P)} {eS eR : NNReal}
    (hs : CloseTo send.eval send'.eval eS) (hr : CloseTo recv.eval recv'.eval eR) :
    CloseTo (initAt C send recv).eval (initAt C send' recv').eval (eS + eR : NNReal) := by
  unfold initAt
  split
  · simp only [ProbComp.eval_map]
    exact (hs.map _).mono (by simp)
  · simp only [ProbComp.eval_bind,ProbComp.eval_pure,ENNReal.coe_add]
    exact (CloseTo.bind_right recv.eval (fun r _ => hs.bind_left _)).trans (hr.bind_left _)

variable {Sid : Type} [Session Sid] [DecidableEq Sid]
  [Nonempty P.Table] [Nonempty P.Seed] [Nonempty P.OutSeed] [Nonempty {Δ : P.L // (P.π Δ) = 1}]
  [Nonempty P.Salt] [Nonempty P.Offset] [Nonempty P.OutSalt]

private theorem casesC (C : Finset (Fin 2)) : C = ∅ ∨ C = {0} ∨ C = {1} ∨ C = Finset.univ :=
  (show ∀ C : Finset (Fin 2), C = ∅ ∨ C = {0} ∨ C = {1} ∨ C = Finset.univ by decide) C

omit [DecidableEq Sid] in
set_option maxHeartbeats 1200000 in
theorem exact_init (sid : Sid) (encS : ProbComp P.EncCoins) (keyS : ProbComp P.KeyCoins)
    (seed : P.Seed) (d : P.Table) (k : ℕ) (C : Finset (Fin 2)) :
    (M6HonestQPTSeed.protocol sid encS keyS seed d k C).init =
      (M6HonestQPTSeed.sampled sid encS keyS seed d (sendCoinsS P encS) (recvCoinsS P keyS) k C).init := by
  rcases casesC C with rfl | rfl | rfl | rfl
  all_goals
    change _ = cast (M6HonestQPTState.state_eq P sid encS keyS k _).symm <$> _
    change _ = id <$> _
    rw [id_map]
    rfl

omit [DecidableEq Sid] in
theorem init_shift (sid : Sid) (encS : ProbComp P.EncCoins) (keyS : ProbComp P.KeyCoins)
    (seed : P.Seed) (d : P.Table) (send : ProbComp (SendCoins P)) (recv : ProbComp (RecvCoins P))
    {eS eR : NNReal} (hs : CloseTo (sendCoinsS P encS).eval send.eval eS)
    (hr : CloseTo (recvCoinsS P keyS).eval recv.eval eR) (k : ℕ) (C : Finset (Fin 2)) :
    M6Resample.InitShift (M6HonestQPTSeed.protocol sid encS keyS seed d k C)
      (M6HonestQPTSeed.sampled sid encS keyS seed d send recv k C) (eS + eR) := by
  refine ⟨(M6HonestQPTSeed.sampled sid encS keyS seed d send recv k C).init,rfl,?_⟩
  rw [exact_init]
  change CloseTo (ProbComp.eval (_ <$> initAt C (sendCoinsS P encS) (recvCoinsS P keyS)))
    (ProbComp.eval (_ <$> initAt C send recv)) _
  simp only [ProbComp.eval_map]
  exact (initAt_close C hs hr).map _

theorem exec_sampled_bound {AQ AR : Type} {LA : ℕ → AQ → Type}
    (sid : Sid) (encS : ProbComp P.EncCoins) (keyS : ProbComp P.KeyCoins) (seed : P.Seed) (d : P.Table)
    (r : RecvCoins P) (send : ProbComp (SendCoins P)) (recv : ProbComp (RecvCoins P))
    {eS eR : NNReal} (hs : CloseTo (sendCoinsS P encS).eval send.eval eS)
    (hr : CloseTo (recvCoinsS P keyS).eval recv.eval eR)
    (A : Quantum.GlobalPort.ScopedAdv 2 (held sid 2) Position.party
      (BatchInput P) (OTOutput P.Output) (Schedule P) (Option (FS.Message P)) AQ AR
      (AuthenticatedLayout.SetupL P Sid) (SetupR P) (ReceiverReal.PL P) (ReceiverReal.NL P) LA)
    (C : Finset (Fin 2))
    (Z : QGlobalEnvironment 2 (BatchInput P) (OTOutput P.Output) AQ AR
      (fun k => Inside (outside (held sid 2) Position.party C) (AuthenticatedLayout.SetupL P Sid k))
      (Inside (outside (held sid 2) Position.party C) (SetupR P)) (ReceiverReal.PL P) LA)
    (k : ℕ) (z : List Bool) :

    Game.advantage (Quantum.GlobalPort.exec (nativeSetup P Sid) (M6Real.protocol sid encS keyS) A C Z k z)
      (Quantum.GlobalPort.exec (nativeSetup P Sid) (M6HonestQPTSeed.sampled sid encS keyS seed d send recv) A C Z k z) ≤
      eS + eR := by
  rw [← exec_eq sid encS keyS seed d r A C Z k z]
  exact M6Resample.real_shift (nativeSetup P Sid) (M6HonestQPTSeed.protocol sid encS keyS seed d) A C Z k z
    (M6HonestQPTSeed.sampled sid encS keyS seed d send recv)
    (init_shift sid encS keyS seed d send recv hs hr k C)

end EchoOT.BatchOT.Global.M6HonestQPTSeedBridge
