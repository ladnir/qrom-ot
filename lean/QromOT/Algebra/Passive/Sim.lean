module

public import QromOT.Security.Receiver.Rows.Worlds

/-!
# The pure helpers of the passive simulator

`hideTails` and `hiddenTags` construct the hidden parts of the passive view.
-/

@[expose] public section

namespace QromOT.BatchOT.Passive

open Finset
open QromOT.BatchOTq.Receiver.Rows (RowHiding)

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

end QromOT.BatchOT.Passive
