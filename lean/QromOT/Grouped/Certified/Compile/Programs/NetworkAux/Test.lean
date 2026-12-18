import QromOT.Grouped.Certified.Compile.Programs.Network
import QromOT.Grouped.Certified.Compile.GatherAux.Table
import QromOT.Grouped.Certified.Honest.HandleAux.Net
import QromOT.Grouped.Certified.Sender.MachineAux.Network

/-! # X1n: the consumer forms of `Compiled.network` elaborate

Not imported by `Network.lean` (so the compiled programs do not depend on the honest handler or
the sender machine). The two examples are exactly the integrator's instantiations:

* X2h (`Honest/HandleAux/Net.lean`): `NetCompiled F` from `Compiled.network` at
  `F.comap callEnc netIndex netIndex_ppt`, with the orders `hF.comap _ _ _`;
* X4m1 (`Sender/MachineAux/Network.lean`): `NetProgram Sid Op` from `Compiled.network` at
  `netFetch Sid Op`, with the orders `(tableFetch_orders Sid).comap _ _ _`.

The sub-programs are the landed X1p1-X1p4 programs, called inside `Compiled.network`.
-/
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1600000
set_option synthInstance.maxSize 4096

namespace QromOT.BatchOT.Grouped.Lattice.Certified.NetworkTest
open Cslib Cslib.Crypto.Protocols.UC Cslib.Crypto.Protocols.UC.Quantum

section X2h
open QromOT.BatchOT.Grouped.Lattice.FourWay.HonestHandle
open QromOT.BatchOT.Grouped.Lattice.FourWay (HonestFetcher)
variable {Sid : Type} [Global.Session Sid] [DecidableEq Sid]

/-- X2h: the network argument `N : NetCompiled F` of `honest_handle`. -/
example (F : HonestFetcher Sid) (hF : F.Orders)
    : NetCompiled F :=
  Compiled.network (F.comap callEnc netIndex netIndex_ppt) (hF.comap _ _ _) call_k
    (fun x => x.1.corrupted) call_C netSched netSched_ppt netMem netMem_ppt

end X2h

section X4m1
open SenderMachine
variable (Sid : Type) [Global.Session Sid] (Op : Type) [DecidableEq Op] [Finite Op]

/-- X4m1: the network argument `NetProgram Sid Op` of the uniform sender machine. -/
example : NetProgram Sid Op :=
  Compiled.network (netFetch Sid Op) ((tableFetch_orders Sid).comap _ _ _) NetIndex.k_ppt
    NetIndex.C NetIndex.C_ppt NetIndex.q NetIndex.q_ppt NetIndex.mem NetIndex.mem_ppt

end X4m1

end QromOT.BatchOT.Grouped.Lattice.Certified.NetworkTest
