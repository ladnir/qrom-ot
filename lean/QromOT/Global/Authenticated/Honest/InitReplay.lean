import QromOT.Global.Authenticated.Honest.Replay

/-! # Coupled initial draws for the native real endpoint -/

noncomputable section
set_option backward.isDefEq.respectTransparency false

namespace QromOT.BatchOT.Global.AuthenticatedReal

open Cslib Cslib.Crypto.Protocols.UC QromOT.BatchOTq AuthenticatedLayout

variable {P : Params} {Sid : Type} [Session Sid] [DecidableEq Sid]
variable [Nonempty P.Table] [Nonempty P.Seed] [Nonempty P.OutSeed]
  [Nonempty {Δ : P.L // P.π Δ = 1}] [Nonempty P.Salt] [Nonempty P.Offset] [Nonempty P.OutSalt]

/-- The old real backend samples the same global baseline and private tapes. -/
def replayInit (sid : Sid) (encS : ProbComp P.EncCoins) (keyS : ProbComp P.KeyCoins) :
    ProbComp (RealState P Sid) := do
  let b ← Programmable.independentTables P Sid
  let r ← recvCoinsS P keyS
  let c ← sendCoinsS P encS
  return (ReceiverFSFaithful.initialState (b sid) r c,b)

/-- A single sample initializes the old experiment and the native counterpart,
including the original baseline with an empty write cache. -/
theorem stockInit_replay (sid : Sid) (encS : ProbComp P.EncCoins) (keyS : ProbComp P.KeyCoins)
    (k : ℕ) (C : Finset (Fin 2)) :
    (stock sid encS keyS k C).init.eval =
      (replayInit sid encS keyS).eval.map fun s =>
        (((), represent sid encS keyS k C s.1), replayBank sid s) := by
  rw [stockInit, native_init]
  simp only [replayInit, ProbComp.eval_bind, ProbComp.eval_pure, PMF.bind_map,
    PMF.map_bind, PMF.pure_map]
  apply congrArg (PMF.bind _)
  funext b
  apply congrArg (PMF.bind _)
  funext r
  apply congrArg (PMF.bind _)
  funext c
  have hb : Function.update b sid (FixedTables.ofState
      (ReceiverFSFaithful.initialState (b sid) r c)) = b := by
    change Function.update b sid (b sid) = b
    exact Function.update_eq_self sid b
  simp only [replayBank, hb]
  change PMF.pure (((), represent sid encS keyS k C
    (ReceiverFSFaithful.initialState (unpack (readTables b) sid) r c)), _) = _
  rw [unpack_read]

end QromOT.BatchOT.Global.AuthenticatedReal
