module

public import EchoOT.BatchOTq.Receiver.Rows.Worlds

/-!
# The pure helpers of the passive simulator (vendored excerpt)

*Vendored excerpt* of `lean/EchoOT/BatchOT/Passive/Sim.lean`, lines 44–56: `hideTails` and
`hiddenTags`, which are pure. The `Prog` code of the old simulator (`passiveTranscript`) is not
vendored: it is the old execution model. `RowHiding` is the copy
`EchoOT.BatchOTq.Receiver.Rows.RowHiding` of `lean-uc` (the old `Receiver.RowHiding` of
`lean/EchoOT/BatchOT/Receiver/Steps.lean` is not vendored), opened here so that the excerpt's text
is unchanged.
-/

@[expose] public section

namespace EchoOT.BatchOT.Passive

open Finset
open EchoOT.BatchOTq.Receiver.Rows (RowHiding)

variable {P : Params}

/-- Replace both tails of a row ciphertext: first the tail of branch `1` by `v1`, then the tail
of branch `0` by `v0`. Only the head of `ct` survives (`BothTails`). -/
def hideTails (H : RowHiding P) (ct : P.RowCt) (v0 v1 : H.Tail) : P.RowCt :=
  H.replaceTail 0 (H.replaceTail 1 ct v1) v0

/-- The tags of the hidden games and of the simulator: on a zero check column the slot `0` tag
is the value `known j` read from the table at the public mixed label `0`; every other tag is
the independent bit `W j v`. -/
def hiddenTags (cv : P.CheckVal) (known : P.Check → ZMod 2) (W : P.Check → ZMod 2 → ZMod 2) :
    P.Check → ZMod 2 → ZMod 2 :=
  fun j v => if P.column cv j = 0 ∧ v = 0 then known j else W j v

/-! ### Program pieces -/

end EchoOT.BatchOT.Passive
