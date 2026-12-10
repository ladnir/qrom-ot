module

public import EchoOT.GlobalOracle

/-!
# The programmable session oracle

A caller chooses a session port classically. Inside that port it may query a
superposition of addresses. The environment uses the same table as the parties.
The ideal simulator can change a single entry of its own session table.
This module specifies the basis operation and the scope of that write.
-/

public section

namespace EchoOT.SessionOracle

variable {Sid X : Type*} {w : Nat}

/-- Update one ideal-oracle entry. A protocol domain can have a finite
field or a bit string as its range. -/
@[expose] def writeEntry {V : Type*} [DecidableEq Sid] [DecidableEq X]
    (tables : Sid → X → V) (sid : Sid) (point : X) (value : V) : Sid → X → V :=
  Function.update tables sid (Function.update (tables sid) point value)

/-- Each session has its own hash with a common address format. Protocol
versions and hash purposes can be included in the address type. -/
abbrev Tables (Sid X : Type*) (w : Nat) := Sid → X → BitVec w

def program [DecidableEq Sid] [DecidableEq X] (tables : Tables Sid X w)
    (sid : Sid) (point : X) (value : BitVec w) : Tables Sid X w :=
  writeEntry tables sid point value

/-- Both a party and the reference use this read-only gate. -/
def port (tables : Tables Sid X w) (sid : Sid) : Equiv.Perm (X × BitVec w) :=
  GlobalOracle.basisPermutation (tables sid)

theorem public_read_after_program [DecidableEq Sid] [DecidableEq X]
    (tables : Tables Sid X w) (sid : Sid) (point : X) (value : BitVec w) :
    port (program tables sid point value) sid (point, 0) = (point, value) := by
  simp [port, GlobalOracle.reference_read, program, writeEntry, Function.update_self]

/-- A reference deriving the Fiat–Shamir trits independently accepts the
hash component after the simulator installs a digest decoding to those trits. -/
theorem public_challenge_after_program {Trits : Type*} [DecidableEq Trits]
    [DecidableEq Sid] [DecidableEq X] (tables : Tables Sid X w) (sid : Sid) (point : X)
    (digest : BitVec w) (decode : BitVec w → Trits) (chosen : Trits)
    (h : decode digest = chosen) :
    GlobalOracle.hashCheck (program tables sid point digest sid) decode point chosen = true := by
  apply (GlobalOracle.hashCheck_eq_true_iff ..).2
  simpa [GlobalOracle.challenge, program, writeEntry] using h

theorem other_session [DecidableEq Sid] [DecidableEq X]
    (tables : Tables Sid X w) {sid other : Sid} (h : other ≠ sid)
    (point : X) (value : BitVec w) :
    port (program tables sid point value) other = port tables other := by
  simp [port, program, writeEntry, Function.update_of_ne h]

theorem other_address [DecidableEq Sid] [DecidableEq X]
    (tables : Tables Sid X w) (sid : Sid) {point addr : X} (h : addr ≠ point)
    (value target : BitVec w) :
    port (program tables sid point value) sid (addr, target) =
      port tables sid (addr, target) := by
  apply (GlobalOracle.query_eq_iff _ _ addr target).2
  simp [program, writeEntry, Function.update_of_ne h]

end EchoOT.SessionOracle
