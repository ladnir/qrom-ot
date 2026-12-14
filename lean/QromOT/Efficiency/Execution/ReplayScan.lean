import QromOT.Efficiency.Execution.ReplayCircuit

/-! # Encoded dictionary storage and replay scan costs -/

noncomputable section
set_option backward.isDefEq.respectTransparency false

namespace QromOT.BatchOT.Global.CertifiedReplay

open Cslib Cslib.Quantum Cslib.Crypto.Protocols.UC Cslib.Crypto.Protocols.UC.Quantum
open Cslib.Crypto.Protocols.UC.GlobalPort (Caller Stamped)
open Cslib.Crypto.Protocols.UC.ProgrammableRO (Position Writes)
open QromOT.BatchOTq AuthenticatedLayout AuthReceiverReplay

variable {P : Params} {Sid J : Type} [Session Sid] [DecidableEq Sid] {L R : J → Type}

abbrev Command (P : Params) (Sid J : Type) :=
  J ⊕ (Caller (Position Sid 2) × Quantum.ProgrammableRO.Request (Value (P := P)))

/-- One continuation bit per record and one terminal bit frame a dense
dictionary or write list. Records contain the complete address and value. -/
def frame {a b : ℕ} (d : List (Bits a × Bits b)) : List Bool :=
  d.flatMap (fun (x,y) => true :: (List.ofFn x ++ List.ofFn y)) ++ [false]

theorem frame_length {a b : ℕ} (d : List (Bits a × Bits b)) :
    (frame d).length = 1 + d.length * (1 + a + b) := by
  induction d with
  | nil => simp [frame]
  | cons r d ih =>
    obtain ⟨x,y⟩ := r
    simp only [frame, List.flatMap_cons, List.length_append, List.length_cons, List.length_ofFn,
      List.length_nil] at ih ⊢
    rw [Nat.succ_mul]
    omega

/-- The fixed-width body of every submitted program has the same size even
when its origin is rejected. The dummy session used to measure a rejected
payload does not affect its encoded width. -/
def writeBody (sid : Sid) (w : Writes (Value (P := P))) : List Bool :=
  frame (w.map (fun x => (encodeAddress sid x.1, (encodeAnswer (P := P) (Sid := Sid) x.1).toFun x.2)))

omit [DecidableEq Sid] in
theorem writeBody_length (sid : Sid) (w : Writes (Value (P := P))) :
    (writeBody sid w).length = 1 + w.length * (1 + A P Sid + B P) := by
  rw [writeBody, frame_length, List.length_map]

/-- Work of the encoded lookup, with a memory input and one clean
compute-copy-uncompute pass. -/
def lookupWork (P : Params) (Sid : Type) [Session Sid] (n : ℕ) : ℕ :=
  revCost (scanGates (A P Sid) (B P) n) (B P)

omit [DecidableEq Sid] in
theorem lookupWork_mono {n m : ℕ} (h : n ≤ m) :
    lookupWork P Sid n ≤ lookupWork P Sid m := by
  unfold lookupWork revCost scanGates
  gcongr

/-- Framing, state scan and copy traffic are counted even for a rejected
program and an empty program. The cache-scan term prices both reading the
old serialized state and writing it back. The write-body term prices reading
the full payload and writing its encoded correction record. -/
def encodedTraffic (P : Params) (Sid : Type) [Session Sid] (n w : ℕ) : ℕ :=
  2 * (1 + n * (1 + A P Sid + B P)) + 2 * (1 + w * (1 + A P Sid + B P))

private def coherentCharge (P : Params) (Sid : Type) [Session Sid] (n : ℕ) :
    Command P Sid J → ℕ
  | .inr (_, .eval) => lookupWork P Sid n
  | _ => 0

/-- One whole command costs at most this encoded scan traffic and one coherent
dictionary evaluation. Decoding and forwarding the caller's opaque party
ports, hash arithmetic, and the underlying eval are separate operations. -/
def scanAllowance (P : Params) (Sid : Type) [Session Sid] (n : ℕ)
    (q : Command P Sid J) : ℕ :=
  1 + encodedTraffic P Sid n (entries q) + coherentCharge P Sid n q

/-- A single scan allowance at a fixed maximum cache size, excluding the
linear term in the number of write entries in this command. -/
def scanBase (P : Params) (Sid : Type) [Session Sid] (n : ℕ) : ℕ :=
  1 + encodedTraffic P Sid n 0 + lookupWork P Sid n

omit [DecidableEq Sid] in
theorem scanAllowance_le (q : Command P Sid J) {n m : ℕ} (hm : n ≤ m) :
    scanAllowance P Sid n q ≤ scanBase P Sid m + 2 * (1 + A P Sid + B P) * entries q := by
  have hM := lookupWork_mono (P := P) (Sid := Sid) hm
  have ht : encodedTraffic P Sid n (entries q) ≤ encodedTraffic P Sid m (entries q) := by
    unfold encodedTraffic
    gcongr
  have hEq : encodedTraffic P Sid m (entries q) =
      encodedTraffic P Sid m 0 + 2 * (1 + A P Sid + B P) * entries q := by
    unfold encodedTraffic
    ring
  unfold scanAllowance scanBase
  have hcase : coherentCharge P Sid n q ≤ lookupWork P Sid m := by
    rcases q with _ | ⟨_, _ | _⟩
    · exact Nat.zero_le _
    · exact hM
    · exact Nat.zero_le _
  rw [hEq] at ht
  omega

/-- Each link in the trace is the actual replay machine's supported step.
A trace records the exact command sequence and the accumulated encoded scan
allowance, including steps that retain the old cache. -/
inductive ScanTrace (t : Sid) :
    Cache P Sid → List (Command P Sid J) → Cache P Sid → ℕ → Prop
  | nil (d) : ScanTrace t d [] d 0
  | cons {d d' f : Cache P Sid} {q : Command P Sid J} {qs : List (Command P Sid J)} {w : ℕ}
      (r : _) (hr : (r,d') ∈ OracleComp.support
        (((machine (L := L) (R := R) t).handle q).run d))
      (tail : ScanTrace t d' qs f w) :
      ScanTrace t d (q :: qs) f (scanAllowance P Sid d.length q + w)

def totalEntries (qs : List (Command P Sid J)) : ℕ := (qs.map entries).sum

/-- For every path, an activation bound and a separate submitted-entry bound
suffice to pay for every full cache scan, including empty and rejected calls. -/
theorem scanTrace_bound (t : Sid) {d f : Cache P Sid} {qs : List (Command P Sid J)} {w cap : ℕ}
    (ht : ScanTrace (L := L) (R := R) t d qs f w)
    (hc : d.length + totalEntries qs ≤ cap) :
    f.length ≤ cap ∧
      w ≤ qs.length * scanBase P Sid cap + 2 * (1 + A P Sid + B P) * totalEntries qs := by
  induction ht generalizing cap with
  | nil d =>
    simp only [totalEntries, List.map_nil, List.sum_nil, Nat.add_zero] at hc
    simp [hc]
  | @cons d d' f q qs w r hr tail ih =>
    have hg := handle_length t q d (r,d') hr
    have hsum : totalEntries (q :: qs) = entries q + totalEntries qs := rfl
    change d'.length ≤ entries q + d.length at hg
    change d.length + (entries q + totalEntries qs) ≤ cap at hc
    obtain ⟨hf,hw⟩ := ih (show d'.length + totalEntries qs ≤ cap by omega)
    refine ⟨hf,?_⟩
    have h := scanAllowance_le q (show d.length ≤ cap by omega)
    rw [hsum, List.length_cons, Nat.succ_mul, Nat.mul_add]
    omega

end QromOT.BatchOT.Global.CertifiedReplay
