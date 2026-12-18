import QromOT.Grouped.Certified.HonestSlot.Machine
import QromOT.Grouped.Certified.Compile.Programs.Body
import QromOT.Grouped.Certified.Compile.Programs.Payload

/-! # X5f (programs): the closed instance of the lazy programs

`lazyPrograms Sid Op : LazyPrograms Sid Op` at X4o's table fetcher (`replyFetch`, `payFetch`,
both `comap`s of `tableFetch` with `tableFetch_orders`), for every finite operation alphabet:

* `reply`: X1p2b's `ReplyProgram.ofBody` of X1p2a's `Compiled.makeBody` with the difference
  argument `δ := b.s.difference.val` (`ReplyAux.differenceVal_ppt`);
* `payload`: X1p4's `Compiled.payload` at the projections of the payload index.
-/
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1600000
set_option synthInstance.maxSize 4096
namespace QromOT.BatchOT.Grouped.Lattice.Certified.HonestSlotMachine
open Cslib Cslib.Quantum Cslib.Crypto Cslib.Probability Cslib.Crypto.Protocols.UC.Quantum
open QromOT.BatchOTq QromOT.BatchOT.Grouped.Shape QromOT.BatchOT.Grouped.Shape.Encoding
open QromOT.BatchOT.Grouped.Lattice.FourWay

variable (Sid : Type) [Global.Session Sid] (Op : Type) [DecidableEq Op] [Finite Op]

/-- **X1p2a's compiled body at the reply fetcher.** -/
def bodyProgram : BodyProgram Sid Op :=
  Compiled.makeBody (replyFetch Sid Op) (replyFetch_orders Sid Op) ReplyIndex.k_ppt
    (fun b => b.s) ReplyIndex.s_ppt (fun b => b.kf) ReplyIndex.kf_ppt
    (fun b => b.s.difference.val)
    (ReplyAux.differenceVal_ppt ReplyIndex.k_ppt (fun b => b.s) ReplyIndex.s_ppt)

/-- **The closed lazy programs** (X1p2a/X1p2b reply, X1p4 payload) at the table fetcher. -/
def lazyPrograms : LazyPrograms Sid Op where
  reply := ReplyProgram.ofBody (bodyProgram Sid Op)
  payload := Compiled.payload (payFetch Sid Op) (payFetch_orders Sid Op) PayIndex.k_ppt
    PayIndex.s PayIndex.s_ppt PayIndex.M PayIndex.M_ppt PayIndex.δ PayIndex.δ_ppt
    PayIndex.u PayIndex.u_ppt

end QromOT.BatchOT.Grouped.Lattice.Certified.HonestSlotMachine
