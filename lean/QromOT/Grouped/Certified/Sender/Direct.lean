import QromOT.Grouped.Certified.Sender.Tape
import QromOT.Grouped.Certified.Sender.DirectAux.Bare

/-! # X4d: the direct machine of the corrupt-sender reduction

On a fixed sender tape `t` (X4t) and challenge `ch`, the rest of the column test is one plain
real run (`fixedTest`). This file gives it as the run of an explicit closed endpoint
`direct E sid t b A a ch` (`DirectAux/Machine.lean`, `directWith`):

* state: the memory of both parties and the programmed cache (`CacheList`, a list, newest first);
  initial state `(t.memory b, [])`;
* base table (a parameter, fixed by the tape): `patchBase sid t.base (t.table b A a ch)`, i.e. the
  patched, reprogrammed local table `t.table b A a ch` in session `sid` and the foreign table
  `t.base` elsewhere (`directBase_self`, `directBase_ne`);
* party and network calls: `party {0}` and `networkAt (directTable sid base cache) {0}`;
* public evaluation: one XOR gate of `directReply E base cache` on the lent wires;
* programming: `CacheList.program` (accepted from a functionality position, prepended).

**`fixedTest_direct`**: `fixedTest E sid Y ρ b A a t w = (direct E sid t b A a (challengeOf k w)).run
Y ρ`, for every caller (no allowance or budget hypothesis). **`fixedTest_bare`**: the same with
`directBare` (no private register), for the comparison with a clean gate machine by `run_pad`.
-/

noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1600000
set_option synthInstance.maxSize 4096
namespace QromOT.BatchOT.Grouped.Lattice.Certified
open Cslib Cslib.Quantum Cslib.Crypto Cslib.Crypto.Protocols.UC Cslib.Crypto.Protocols.UC.Quantum
open QromOT.BatchOTq QromOT.BatchOT.Grouped.Shape QromOT.BatchOT.Grouped.Shape.Encoding
open FS.Growing FS.Seeded Seeded FourWay Direct

variable {Sid : Type} [Global.Session Sid] [DecidableEq Sid] {k Q : ℕ}
  (E : (shape k).Encoding Sid) (sid : Sid)

/-- **The base table of the direct machine** on tape `t` and challenge `ch`: the patched local
table of the run in session `sid`, the seeded foreign table elsewhere. -/
def directBase (t : SenderTape Sid k Q) (b : (shape k).A) (A : Finset (shape k).A)
    (a : (shape k).A) (ch : Switch.Challenge (shape k)) : Base (shape k) Sid :=
  patchBase sid t.base (t.table b A a ch)

/-- **The direct machine** of the corrupt-sender reduction on tape `t` and challenge `ch`. -/
def direct (t : SenderTape Sid k Q) (b : (shape k).A) (A : Finset (shape k).A)
    (a : (shape k).A) (ch : Switch.Challenge (shape k)) : E.Endpoint :=
  directWith E sid {0} (directBase sid t b A a ch) (t.memory b)

section Base
variable (t : SenderTape Sid k Q) (b : (shape k).A) (A : Finset (shape k).A) (a : (shape k).A)
  (ch : Switch.Challenge (shape k))

theorem directBase_self (x : (shape k).Address) :
    directBase sid t b A a ch (sid, x) = t.table b A a ch x :=
  ite_eq_left rfl

theorem directBase_ne {j : Sid} (h : j ≠ sid) (x : (shape k).Address) :
    directBase sid t b A a ch (j, x) = t.base (j, x) :=
  ite_eq_right h

/-- The local table of the run: the newest cached write of session `sid`, else the patched
local table of the tape. -/
theorem directTable_tape (cache : CacheList (shape k) Sid) (x : (shape k).Address) :
    directTable sid (directBase sid t b A a ch) cache x =
      ((cache.dlookup (sid, x)).getD (t.table b A a ch x)) := by
  change (cache.dlookup (sid, x)).getD (directBase sid t b A a ch (sid, x)) = _
  rw [directBase_self]

end Base

variable {W Ref : Type} [Wires W] [Fintype Ref] [DecidableEq Ref]

/-- **X4d: the fixed-tape test is the run of the direct machine.** -/
theorem fixedTest_direct (Y : E.CallerProgram W Bool) (ρ : Device W Ref) (b : (shape k).A)
    (A : Finset (shape k).A) (a : (shape k).A) (t : SenderTape Sid k Q) (w : List Bool) :
    fixedTest E sid Y ρ b A a t w = (direct E sid t b A a (challengeOf k w)).run Y ρ :=
  play_fresh E sid {0} _ _ _ Y ρ

/-- **X4d without a private register**: the fixed-tape test is the run of `directBare`, the
form compared with a clean gate machine by `CertifiedGate.run_pad` (X4g2). -/
theorem fixedTest_bare (Y : E.CallerProgram W Bool) (ρ : Device W Ref) (b : (shape k).A)
    (A : Finset (shape k).A) (a : (shape k).A) (t : SenderTape Sid k Q) (w : List Bool) :
    fixedTest E sid Y ρ b A a t w =
      (directBare E sid {0} (directBase sid t b A a (challengeOf k w)) (t.memory b)).run Y ρ :=
  bare_run E sid {0} _ _ Y ρ

end QromOT.BatchOT.Grouped.Lattice.Certified
