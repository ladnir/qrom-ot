import CslibFrontier.Crypto.Protocols.UC.Machine.RunWith
import CslibFrontier.Crypto.Protocols.UC.Quantum.QPT.Closed
import CslibFrontier.Computability.Circuit.Quantum.Oracle.Controller.Circuit
import EchoOT.BatchOT.Global.AuthenticatedQueries
import EchoOT.BatchOT.Global.AuthenticatedLayout
import EchoOT.BatchOT.Global.ReceiverBasisRead
import CslibFrontier.Computability.QueryComplexity.Quantum.XorComposition

/-! # Replaying authenticated foreign writes over a public oracle -/

noncomputable section
set_option backward.isDefEq.respectTransparency false
namespace EchoOT.BatchOT.Global.AuthReceiverReplay

open Cslib Cslib.Quantum Cslib.Crypto.Protocols.UC Cslib.Crypto.Protocols.UC.Quantum
open Cslib.Crypto.Protocols.UC.GlobalPort (Stamped Caller outside)
open Cslib.Crypto.Protocols.UC.ProgrammableRO (Position Writes)
open Cslib.Crypto.Protocols.UC.Quantum.ProgrammableRO (held)
open EchoOT.BatchOTq AuthenticatedLayout Programmable SessionRouting

variable {P : Params} {Sid J : Type} [Session Sid] [DecidableEq Sid] {L R : J → Type}

abbrev A (P : Params) (Sid : Type) [Session Sid] := GlobalLayout.addressBits P Sid
abbrev B (P : Params) := GlobalLayout.answerBits P
abbrev Scratch (P : Params) (Sid : Type) [Session Sid] := Fin (A P Sid + B P)
abbrev Cache (P : Params) (Sid : Type) [Session Sid] := List (Word (A P Sid) × Word (B P))

def correction (d : Cache P Sid) (x : Word (A P Sid)) : Word (B P) :=
  (d.lookup x).getD 0

abbrev Ports (P : Params) (Sid W : Type) [Session Sid] {J : Type} (L R : J → Type) :=
  QPorts W (Sum.elim L (PublicLend (A P Sid) (B P))) (R ⊕ₒ PublicSpec)

def readBatch {W : Type} (e : Scratch P Sid ↪ W) (sid : Sid) :
    Writes (Value (P := P)) → ProbOracleComp (Ports P Sid W L R) (Cache P Sid)
  | [] => pure []
  | ⟨x, v⟩ :: rest => do
    let a := encodeAddress sid x
    let old ← ReceiverBasisRead.readPublic (OtherL := L) (OtherSpec := R) e a
    let tail ← readBatch e sid rest
    return (a, old + encodeAnswer (Sid := Sid) x v) :: tail

def machine (t : Sid) :
    QMachine (Scratch P Sid) (Sum.elim L (PublicLend (A P Sid) (B P))) (R ⊕ₒ PublicSpec)
      (Sum.elim L (Stamped (Position Sid 2) (SetupL P Sid 0)))
      (R ⊕ₒ Stamped (Position Sid 2) (SetupR P)) where
  State := Cache P Sid
  init := pure []
  handle
    | .inl j => fun d =>
      (fun r => (r,d)) <$> ProbOracleComp.query
        (spec := Ports P Sid (Scratch P Sid ⊕ L j) L R)
        (.inr ⟨.inl j, Function.Embedding.inr⟩)
    | .inr (_, .eval) => fun d => do
      ProbOracleComp.query
        (spec := Ports P Sid (Scratch P Sid ⊕ Scratch P Sid) L R)
        (.inr ⟨.inr .eval, Function.Embedding.inr⟩)
      ProbOracleComp.query
        (spec := Ports P Sid (Scratch P Sid ⊕ Scratch P Sid) L R)
        (.inl ⟨_, Function.Embedding.inr, .unitary (xorGate (correction d))⟩)
      return ((),d)
    | .inr (c, .program w) => fun d =>
      match c with
      | .component ⟨sid, none⟩ =>
        if sid = t then pure (false,d) else do
          let next ← readBatch (L := L) (R := R)
            (Function.Embedding.inl : Scratch P Sid ↪ Scratch P Sid ⊕ Empty) sid w
          return (true, next ++ d)
      | _ => pure (false,d)

open OracleComp (IsCostBounded IsCostBoundedPot)

/-- The compiled caller charges a global evaluation once and reserves one
unmodified oracle read for each submitted assignment. -/
def inputCost {J : Type} : J ⊕ (Caller (Position Sid 2) × Quantum.ProgrammableRO.Request
    (Value (P := P))) → ℕ
  | .inl _ => 0
  | .inr (_, .eval) => 1
  | .inr (_, .program w) => w.length

def outputCost {J : Type} : J ⊕ Public → ℕ
  | .inl _ => 0
  | .inr .eval => 1

omit [DecidableEq Sid] in
theorem readPublic_cost {W : Type} (e : Scratch P Sid ↪ W) (a : Word (A P Sid)) :
    IsCostBounded (portCost (outputCost (J := J)))
      (ReceiverBasisRead.readPublic (OtherL := L) (OtherSpec := R) e a) 1 := by
  unfold ReceiverBasisRead.readPublic ReceiverBasisRead.readWord
  refine IsCostBounded.bind (n := 0) (m := 1) ?_ ?_
  · exact IsCostBounded.query _
  intro _
  refine IsCostBounded.bind (n := 1) (m := 0) ?_ ?_
  · exact IsCostBounded.query _
  intro _
  exact (IsCostBounded.query _).bind (m := 0) (fun _ =>
    (IsCostBounded.query _).bind (m := 0) (fun _ => .pure _ 0))

omit [DecidableEq Sid] in
theorem readBatch_cost {W : Type} (e : Scratch P Sid ↪ W) (s : Sid)
    (w : Writes (Value (P := P))) :
    IsCostBounded (portCost (outputCost (J := J))) (readBatch (L := L) (R := R) e s w)
      w.length := by
  induction w with
  | nil => exact .pure _ 0
  | cons entry rest ih =>
    obtain ⟨x, v⟩ := entry
    rw [List.length_cons, Nat.add_comm]
    unfold readBatch
    exact (readPublic_cost (L := L) (R := R) e (encodeAddress s x)).bind
      (fun _ => ih.bind (m := 0) (fun _ => .pure _ 0))

theorem handle_cost (t : Sid) (q) (d : Cache P Sid) :
    IsCostBounded (portCost (outputCost (J := J))) (((machine (L := L) (R := R) t).handle q).run d)
      (inputCost q) := by
  rcases q with j | ⟨c, _ | w⟩
  · exact (OracleComp.isCostBounded_map_iff _ _ _).mpr (IsCostBounded.query _)
  · exact (IsCostBounded.query _).bind (m := 0) (fun _ =>
      (IsCostBounded.query _).bind (m := 0) (fun _ => .pure _ 0))
  · rcases c with _ | _ | ⟨s, _ | i⟩
    · exact .pure _ _
    · exact .pure _ _
    · by_cases h : s = t
      · simp only [machine, StateT.run, h, ↓reduceIte]
        exact .pure _ _
      · simp only [machine, StateT.run, h, ↓reduceIte]
        exact (readBatch_cost (L := L) (R := R) _ s w).bind (m := 0) (fun _ => .pure _ 0)
    · exact .pure _ _

theorem link_cost {W α : Type} (t : Sid)
    (Y : ProbOracleComp (QPorts W (Sum.elim L (Stamped (Position Sid 2) (SetupL P Sid 0)))
      (R ⊕ₒ Stamped (Position Sid 2) (SetupR P))) α) {q : ℕ}
    (h : IsCostBounded (portCost inputCost) Y q) :
    IsCostBounded (portCost outputCost) (((machine (L := L) (R := R) t).host W).link Y) q := by
  have hc := QMachine.isCostBounded_host_link_of_pot (machine (L := L) (R := R) t) W
    (c := inputCost) (cI := outputCost) (fun _ => 0) 0 (fun _ => le_rfl)
    (fun g s => by
      simpa only [Nat.add_zero, Nat.zero_add] using
        (IsCostBoundedPot.of_isCostBounded (m := 0) (Φ := fun _ => 0)
          (handle_cost (L := L) (R := R) t g s) (fun _ => le_rfl))) h
  simpa only [Nat.add_zero, Nat.zero_add] using hc
/-- The value computed by the batch compiler when its basis reads return the
old public answers. This is used only to relate the executed programs. -/
def deltaBatch (base : Word (A P Sid) → Word (B P)) (s : Sid)
    (w : Writes (Value (P := P))) : Cache P Sid :=
  w.map fun ⟨x,v⟩ => (encodeAddress s x, base (encodeAddress s x) + encodeAnswer (Sid := Sid) x v)

theorem lookup_deltaBatch (base : Word (A P Sid) → Word (B P)) (s : Sid)
    (w : Writes (Value (P := P))) (u : Word (A P Sid)) :
    (deltaBatch base s w).lookup u =
      match decodeAddress u with
      | some (i,x) =>
        if i = s ∧ u = encodeAddress s x then
          (w.dlookup x).map (fun v => base u + encodeAnswer (Sid := Sid) x v)
        else none
      | none => none := by
  classical
  have heq (n : ℕ) : LawfulBEq (Word n) := by infer_instance
  let hl : LawfulBEq (Word (A P Sid)) := heq _
  let hr : ReflBEq (Word (A P Sid)) := hl.toReflBEq
  have heq (n : ℕ) : LawfulBEq (Word n) := by infer_instance
  let hl : LawfulBEq (Word (A P Sid)) := heq _
  let hr : ReflBEq (Word (A P Sid)) := hl.toReflBEq
  induction w with
  | nil => cases decodeAddress (P := P) (Sid := Sid) u <;> simp [deltaBatch]
  | cons entry rest ih =>
    obtain ⟨key,v⟩ := entry
    by_cases hu : u = encodeAddress s key
    · subst u
      simp [deltaBatch]
    · have hleft : (deltaBatch base s (⟨key,v⟩ :: rest)).lookup u =
          (deltaBatch base s rest).lookup u := by simp [deltaBatch, List.lookup, beq_eq_false_iff_ne.mpr hu]
      rw [hleft, ih]
      cases hdecode : decodeAddress (P := P) (Sid := Sid) u with
      | none => rfl
      | some p =>
        obtain ⟨i,x⟩ := p
        by_cases h : i = s ∧ u = encodeAddress s x
        · have hx : x ≠ key := fun hkey => hu (h.2.trans (congrArg (encodeAddress s) hkey))
          simp [h, List.dlookup_cons_ne, hx]
        · simp [h]

omit [DecidableEq Sid] in
theorem correction_gate (base : Word (A P Sid) → Word (B P)) (d : Cache P Sid) :
    xorGate (correction d) * xorGate base = xorGate (correction d + base) :=
  xorGate_mul _ _
/-- Resolve a batch against a fixed public evaluator. The executable caller
uses readBatch, whose public imports are resolved by the actual setup. -/
def resolvedBatch {W : Type} (e : Scratch P Sid ↪ W) (s : Sid)
    (base : Word (A P Sid) → Word (B P)) :
    Writes (Value (P := P)) → ProbOracleComp (WriteExecution.ClosedPorts W) (Cache P Sid)
  | [] => pure []
  | ⟨x, v⟩ :: rest => do
    let a := encodeAddress s x
    let old ← ReceiverBasisRead.closedRead e a base
    let tail ← resolvedBatch e s base rest
    return (a, old + encodeAnswer (Sid := Sid) x v) :: tail

omit [DecidableEq Sid] in
theorem run_resolvedBatch {m : ℕ} {Ref : Type} [Fintype Ref] [DecidableEq Ref]
    (s : Sid) (base : Word (A P Sid) → Word (B P)) (w : Writes (Value (P := P)))
    (ρ : DeviceState m Ref Unit) :
    ProbOracleComp.runWith (closedHandler (Fin (m + (A P Sid + B P))))
      (resolvedBatch (Fin.natAddEmb m) s base w) (zeroExtend ρ (A P Sid + B P)) =
      PMF.pure (deltaBatch base s w,zeroExtend ρ (A P Sid + B P)) := by
  induction w with
  | nil => rfl
  | cons entry rest ih =>
    obtain ⟨x,v⟩ := entry
    rw [resolvedBatch, ProbOracleComp.runWith_bind, ReceiverBasisRead.run_closedRead,
      PMF.pure_bind, ProbOracleComp.runWith_bind, ih, PMF.pure_bind, ProbOracleComp.runWith_pure]
    rfl

/-- Logical output of the replayed gate on an arbitrary address. -/
def answer (base : Word (A P Sid) → Word (B P)) (d : Cache P Sid) :
    Word (A P Sid) → Word (B P) :=
  correction d + base

omit [DecidableEq Sid] in
theorem lookup_append (d d' : Cache P Sid) (u : Word (A P Sid)) :
    (d ++ d').lookup u = (d.lookup u).or (d'.lookup u) := by
  induction d with
  | nil => rfl
  | cons e rest ih =>
    obtain ⟨x,v⟩ := e
    simp only [List.cons_append, List.lookup]
    cases u == x with
    | false => exact ih
    | true => rfl

omit [DecidableEq Sid] in
theorem answer_prepend_empty (base : Word (A P Sid) → Word (B P))
    (d d' : Cache P Sid) (u : Word (A P Sid)) (h : d'.lookup u = none) :
    answer base (d' ++ d) u = answer base d u := by
  simp [answer, correction, lookup_append, h]

omit [DecidableEq Sid] in
theorem answer_prepend_found (base : Word (A P Sid) → Word (B P))
    (d d' : Cache P Sid) (u : Word (A P Sid)) (v : Word (B P))
    (h : d'.lookup u = some (base u + v)) :
    answer base (d' ++ d) u = v := by
  simp only [answer, Pi.add_apply, correction, lookup_append, h]
  change (base u + v) + base u = v
  funext k
  have hself : base u k + base u k = 0 := by cases base u k <;> rfl
  simpa only [Pi.add_apply] using
    (show (base u k + v k) + base u k = v k by rw [add_right_comm, hself, zero_add])
omit [DecidableEq Sid] in
theorem encode_of_decode {u : Word (A P Sid)} {p : Sid × Key P}
    (h : decodeAddress u = some p) : encodeAddress p.1 p.2 = u := by
  unfold decodeAddress at h
  split at h
  · contradiction
  · rename_i domain word hu
    have hout := EchoOT.BatchOTq.code_of_decode_eq_some hu
    cases domain <;>
      (change (EchoOT.BatchOTq.decode _ word).map _ = some p at h
       obtain ⟨x, hin, rfl⟩ := Option.map_eq_some_iff.mp h
       have e := EchoOT.BatchOTq.code_of_decode_eq_some hin
       rw [← hout, ← e]
       rfl)



abbrev Bank (P : Params) (Sid : Type) := Quantum.ProgrammableRO.State Sid (Value (P := P))

def bankAnswer (g : Bank P Sid) : Word (A P Sid) → Word (B P) :=
  g.answer (encodeAnswer (Sid := Sid)) decodeAddress

/-- A compiled controller batch has exactly the effect of the native
authenticated write, provided that the cache represented the old state. -/
theorem answer_program (base : Word (A P Sid) → Word (B P)) (d : Cache P Sid)
    (g : Bank P Sid) (s : Sid) (w : Writes (Value (P := P)))
    (h : answer base d = bankAnswer g) :
    answer base (deltaBatch base s w ++ d) =
      bankAnswer (g.program (.component (⟨s,none⟩ : Position Sid 2)) w).2 := by
  funext u
  have hw := lookup_deltaBatch base s w u
  cases hu : decodeAddress (P := P) (Sid := Sid) u with
  | none =>
    rw [hu] at hw
    rw [answer_prepend_empty _ _ _ _ hw, h]
    simp [bankAnswer, Quantum.ProgrammableRO.State.answer,
      Cslib.Quantum.CompressedOracle.typedTableAnswer, hu]
  | some p =>
    obtain ⟨i,x⟩ := p
    rw [hu] at hw
    have ho := Quantum.ProgrammableRO.State.answer_some (encodeAnswer (Sid := Sid)) g hu
    have hn := Quantum.ProgrammableRO.State.answer_some (encodeAnswer (Sid := Sid))
      (g.program (.component (⟨s,none⟩ : Position Sid 2)) w).2 hu
    change bankAnswer g u = _ at ho
    change bankAnswer (g.program (.component (⟨s,none⟩ : Position Sid 2)) w).2 u = _ at hn
    rw [hn, Quantum.ProgrammableRO.State.lookup_program]
    by_cases hi : i = s
    · subst i
      have hc : s = s ∧ u = encodeAddress s x := ⟨rfl, (encode_of_decode hu).symm⟩
      dsimp only at hw
      rw [ite_eq_left hc] at hw
      simp only [↓reduceIte]
      cases hx : w.dlookup x with
      | none =>
        rw [hx] at hw
        rw [answer_prepend_empty _ _ _ _ hw, h, ho]
        rfl
      | some v =>
        rw [hx] at hw
        exact answer_prepend_found _ _ _ _ _ hw
    · simp only [hi, false_and, ↓reduceIte] at hw
      rw [ite_eq_right hi, answer_prepend_empty _ _ _ _ hw, h, ho]
/-- The cache has no entries in the target session. -/
def foreign (t : Sid) (d : Cache P Sid) : Prop :=
  ∀ u, (decodeAddress (P := P) u).map Prod.fst = some t → d.lookup u = none

omit [DecidableEq Sid] in
theorem foreign_empty (t : Sid) : foreign t ([] : Cache P Sid) := fun _ _ => rfl

theorem foreign_prepend (base : Word (A P Sid) → Word (B P))
    {t s : Sid} {d : Cache P Sid} (hs : s ≠ t) (hd : foreign t d)
    (w : Writes (Value (P := P))) : foreign t (deltaBatch base s w ++ d) := by
  intro u hu
  rw [lookup_append, hd u hu, lookup_deltaBatch]
  cases he : decodeAddress (P := P) (Sid := Sid) u with
  | none => rfl
  | some p =>
    obtain ⟨i,x⟩ := p
    rw [he] at hu
    have hit : i = t := Option.some.inj hu
    simp [hit, Ne.symm hs]

omit [DecidableEq Sid] in
/-- Target answers can change underneath the compiler. Since it records only
foreign assignments, their changes are passed through without correction. -/
theorem answer_target (base : Word (A P Sid) → Word (B P))
    {t : Sid} {d : Cache P Sid} (hd : foreign t d) (u : Word (A P Sid))
    (hu : (decodeAddress (P := P) u).map Prod.fst = some t) : answer base d u = base u := by
  simp [answer, correction, hd u hu]
/-- Resolve a fixed public evaluator on the exact requested wire placement.
The local port is supplied by the surrounding endpoint. -/
def resolveCall {W : Type} (base : Word (A P Sid) → Word (B P))
    (endpoint : ∀ j, (L j ↪ W) → ProbOracleComp (WriteExecution.ClosedPorts W) (R j)) :
    (q : QOp W ⊕ (Σ j, Sum.elim L (PublicLend (A P Sid) (B P)) j ↪ W)) →
      ProbOracleComp (WriteExecution.ClosedPorts W) (Ports P Sid W L R q)
  | .inl op => ProbOracleComp.query (spec := WriteExecution.ClosedPorts W) (.inl op)
  | .inr ⟨.inl j,e⟩ => endpoint j e
  | .inr ⟨.inr .eval,e⟩ => WriteExecution.evalOn e (xorGate base)

omit [DecidableEq Sid] in
theorem simulate_readBatch {W : Type} (e : Scratch P Sid ↪ W) (s : Sid)
    (base : Word (A P Sid) → Word (B P))
    (endpoint : ∀ j, (L j ↪ W) → ProbOracleComp (WriteExecution.ClosedPorts W) (R j))
    (w : Writes (Value (P := P))) :
    ProbOracleComp.simulate (resolveCall base endpoint) (readBatch e s w) =
      resolvedBatch e s base w := by
  induction w with
  | nil => rfl
  | cons entry rest ih =>
    obtain ⟨x,v⟩ := entry
    simp only [readBatch, resolvedBatch, ProbOracleComp.simulate_bind,
      ProbOracleComp.simulate_pure, ih]
    rfl

omit [DecidableEq Sid] in
theorem evolve_replay {m : ℕ} {Ref : Type} [Fintype Ref] [DecidableEq Ref]
    (e : Scratch P Sid ↪ Fin m) (base : Word (A P Sid) → Word (B P)) (d : Cache P Sid)
    (ρ : DeviceState m Ref Unit) :
    (ρ.evolve (place e (xorGate base))).evolve (place e (xorGate (correction d))) =
      ρ.evolve (place e (xorGate (answer base d))) := by
  rw [← DeviceState.evolve_mul, ← map_mul, correction_gate]
  rfl
abbrev Runtime (W Ref σ : Type) [Wires W] [Fintype Ref] [DecidableEq Ref] :=
  σ × DeviceState (Wires.card W) Ref Unit

abbrev WidePorts (P : Params) (Sid W : Type) [Session Sid] {J : Type} (L R : J → Type) :=
  QPorts W (Sum.elim L (Stamped (Position Sid 2) (SetupL P Sid 0)))
    (R ⊕ₒ Stamped (Position Sid 2) (SetupR P))

variable {W Ref σ : Type} [Wires W] [Fintype Ref] [DecidableEq Ref]

/-- The public endpoint's step may read or update private state. The wires
loaned to its classical activations are immaterial. -/
def oldHandler (base : σ → Word (A P Sid) → Word (B P))
    (step : ∀ j, σ → PMF (R j × σ)) :
    (q : QOp W ⊕ (Σ j, Sum.elim L (PublicLend (A P Sid) (B P)) j ↪ W)) →
    StateT (Runtime W Ref σ) PMF (Ports P Sid W L R q)
  | .inl op => fun (s,ρ) => (closedHandler (Ref := Ref) W (.inl op) ρ).map (fun (a,ρ') => (a,s,ρ'))
  | .inr ⟨.inl j,_⟩ => fun (s,ρ) => (step j s).map (fun (r,s') => (r,s',ρ))
  | .inr ⟨.inr .eval,e⟩ => fun (s,ρ) =>
    PMF.pure ((),s,ρ.evolve (place (e.trans Wires.equiv.toEmbedding) (xorGate (base s))))

/-- The stamped handler with the same endpoint transitions and an explicitly
maintained cache of foreign corrections. Each write entry in a batch reads
from the public bank, including later assignments to an already patched key. -/
def effectiveHandler (t : Sid) (base : σ → Word (A P Sid) → Word (B P))
    (step : ∀ j, σ → PMF (R j × σ)) :
    (q : QOp W ⊕ (Σ j, Sum.elim L (Stamped (Position Sid 2) (SetupL P Sid 0)) j ↪ W)) →
    StateT (Cache P Sid × Runtime W Ref σ) PMF (WidePorts P Sid W L R q)
  | .inl op => fun (d,s,ρ) =>
    (closedHandler (Ref := Ref) W (.inl op) ρ).map (fun (a,ρ') => (a,d,s,ρ'))
  | .inr ⟨.inl j,_⟩ => fun (d,s,ρ) =>
    (step j s).map (fun (r,s') => (r,d,s',ρ))
  | .inr ⟨.inr (_, .eval),e⟩ => fun (d,s,ρ) =>
    PMF.pure ((),d,s,ρ.evolve (place (e.trans Wires.equiv.toEmbedding) (xorGate (answer (base s) d))))
  | .inr ⟨.inr (c, .program w),_⟩ => fun (d,s,ρ) =>
    match c with
    | .component ⟨sid,none⟩ =>
      if sid = t then PMF.pure (false,d,s,ρ)
      else PMF.pure (true,deltaBatch (base s) sid w ++ d,s,ρ)
    | _ => PMF.pure (false,d,s,ρ)
omit [DecidableEq Sid] in
set_option maxHeartbeats 1500000 in
theorem run_old_readPublic
    (base : σ → Word (A P Sid) → Word (B P)) (step : ∀ j, σ → PMF (R j × σ))
    (s : σ) (ρ : DeviceState (Wires.card W) Ref Unit) (a : Word (A P Sid)) :
    ProbOracleComp.runWith (oldHandler (W := W ⊕ Scratch P Sid) base step)
      (ReceiverBasisRead.readPublic (OtherL := L) (OtherSpec := R) Function.Embedding.inr a)
      (s, zeroExtend ρ (A P Sid + B P)) =
        PMF.pure (base s a,s,zeroExtend ρ (A P Sid + B P)) := by
  have h := ReceiverBasisRead.run_closedRead ρ a (base s)
  have h' := congrArg (PMF.map (fun (r,ρ') => (r,s,ρ'))) h
  rw [PMF.pure_map] at h'
  refine Eq.trans ?_ h'
  let e : Scratch P Sid ↪ Fin (Wires.card W + (A P Sid + B P)) := Fin.natAddEmb (Wires.card W)
  have hcode : ReceiverBasisRead.closedRead e a (base s) = (do
    WriteExecution.evalOn e (OracleLayout.xorConstGate (Fin.append a 0))
    WriteExecution.evalOn e (xorGate (base s))
    let measured ← ProbOracleComp.query (spec := WriteExecution.ClosedPorts _) (.inl ⟨_,e,.measure⟩)
    WriteExecution.evalOn e (OracleLayout.xorConstGate measured)
    return xorOutput measured) := rfl
  change _ = (ProbOracleComp.runWith _ (ReceiverBasisRead.closedRead e a (base s)) _).map _
  rw [hcode]
  simp only [ReceiverBasisRead.readPublic, ReceiverBasisRead.readWord,
    ProbOracleComp.runWith_bind, ProbOracleComp.runWith_query, ProbOracleComp.runWith_pure,
    WriteExecution.evalOn, oldHandler,
    closedHandler_unitary, closedHandler_measure, PMF.pure_map, PMF.pure_bind, PMF.bind_map,
    PMF.map_bind, Function.comp_def]
  rfl

omit [DecidableEq Sid] in
theorem run_old_readBatch
    (base : σ → Word (A P Sid) → Word (B P)) (step : ∀ j, σ → PMF (R j × σ))
    (s : σ) (ρ : DeviceState (Wires.card W) Ref Unit) (sid : Sid) (w : Writes (Value (P := P))) :
    ProbOracleComp.runWith (oldHandler (W := W ⊕ Scratch P Sid) base step)
      (readBatch (L := L) (R := R) Function.Embedding.inr sid w)
      (s, zeroExtend ρ (A P Sid + B P)) =
        PMF.pure (deltaBatch (base s) sid w,s,zeroExtend ρ (A P Sid + B P)) := by
  induction w with
  | nil => rfl
  | cons p rest ih =>
    obtain ⟨x,v⟩ := p
    rw [readBatch, ProbOracleComp.runWith_bind, run_old_readPublic, PMF.pure_bind,
      ProbOracleComp.runWith_bind, ih, PMF.pure_bind, ProbOracleComp.runWith_pure]
    rfl
omit [DecidableEq Sid] in
theorem simulate_readBatch_wire {V V' : Type} (e : Scratch P Sid ↪ V) (f : V ↪ V')
    (s : Sid) (w : Writes (Value (P := P))) :
    ProbOracleComp.simulate (wireMap f) (readBatch (L := L) (R := R) e s w) =
      readBatch (e.trans f) s w := by
  induction w with
  | nil => rfl
  | cons entry rest ih =>
    obtain ⟨x,v⟩ := entry
    simp only [readBatch, ProbOracleComp.simulate_bind, ProbOracleComp.simulate_pure, ih]
    rfl
/-- Append the compiler's idle scratch to the original quantum state. -/
def extend (st : Cache P Sid × Runtime W Ref σ) :
    Cache P Sid × Runtime (W ⊕ Scratch P Sid) Ref σ :=
  (st.1,st.2.1,zeroExtend st.2.2 (A P Sid + B P))

set_option maxHeartbeats 1000000 in
theorem host_replay
    (t : Sid) (base : σ → Word (A P Sid) → Word (B P))
    (step : ∀ j, σ → PMF (R j × σ))
    (q : QOp W ⊕ (Σ j, Sum.elim L (Stamped (Position Sid 2) (SetupL P Sid 0)) j ↪ W))
    (st : Cache P Sid × Runtime W Ref σ) :
    (effectiveHandler t base step q st).map (Prod.map id extend) =
      (ProbOracleComp.runWith (oldHandler base step)
        ((((machine (L := L) (R := R) t).host W).handle q).run st.1)
        (extend st).2).map (fun ((r,d),u) => (r,d,u)) := by
  obtain ⟨d,s,ρ⟩ := st
  rcases q with op | ⟨j | ⟨c, _ | w⟩,e⟩
  · rw [QMachine.host_handle_inl, ProbOracleComp.runWith_map, ProbOracleComp.runWith_query]
    simp only [effectiveHandler, oldHandler, PMF.map_comp, extend, Function.comp_def,
      Prod.map_apply, id_eq]
    have hc := closedHandler_zeroExtend (P := Scratch P Sid) op ρ
    have hm := congrArg (PMF.map (fun (r,u) => (r,d,s,u))) hc
    simp only [PMF.map_comp, Function.comp_def] at hm
    exact hm
  · rw [QMachine.host_handle_inr]
    simp only [machine, StateT.run, ProbOracleComp.simulate_map, ProbOracleComp.simulate_query,
      ProbOracleComp.runWith_map, wireMap, ProbOracleComp.runWith_query, oldHandler, effectiveHandler,
      PMF.map_comp, extend, Function.comp_def, Prod.map_apply, id_eq]
  · rw [QMachine.host_handle_inr]
    simp only [machine, StateT.run, ProbOracleComp.simulate_bind, ProbOracleComp.simulate_query,
      ProbOracleComp.simulate_pure, wireMap, ProbOracleComp.runWith_bind, ProbOracleComp.runWith_query,
      ProbOracleComp.runWith_pure, oldHandler, QOp.map, closedHandler_unitary, effectiveHandler, extend,
      PMF.pure_map, PMF.pure_bind, Prod.map_apply, id_eq]
    have he : (Function.Embedding.inr : Scratch P Sid ↪ Scratch P Sid ⊕ Scratch P Sid).trans
        (resolve e) = e.trans (Function.Embedding.inl : W ↪ W ⊕ Scratch P Sid) := by
      ext i
      rfl
    rw [he, evolve_replay, trans_inl_wiresEquiv, zeroExtend_evolve_place]
    rfl
  · rw [QMachine.host_handle_inr]
    rcases c with _ | _ | ⟨sid,_ | p⟩
    · simp [machine, effectiveHandler, StateT.run, extend]
    · simp [machine, effectiveHandler, StateT.run, extend]
    · by_cases hs : sid = t
      · simp only [machine, effectiveHandler, StateT.run, hs, ↓reduceIte, extend,
          ProbOracleComp.simulate_pure, ProbOracleComp.runWith_pure, PMF.pure_map]
        rfl
      · simp only [machine, effectiveHandler, StateT.run, hs, ↓reduceIte, extend,
          ProbOracleComp.simulate_bind, ProbOracleComp.simulate_pure, simulate_readBatch_wire]
        have he : (Function.Embedding.inl : Scratch P Sid ↪ Scratch P Sid ⊕ Empty).trans
            (resolve e) = (Function.Embedding.inr : Scratch P Sid ↪ W ⊕ Scratch P Sid) := by
          ext i
          rfl
        rw [he, ProbOracleComp.runWith_bind, run_old_readBatch, PMF.pure_bind,
          ProbOracleComp.runWith_pure, PMF.pure_map, PMF.pure_map]
        rfl
    · simp [machine, effectiveHandler, StateT.run, extend]

/-- Running the actual hosted replay program against the public endpoint has
the adaptive law of the original program with the effective bank handler. -/
theorem run_replay {α : Type}
    (t : Sid) (base : σ → Word (A P Sid) → Word (B P))
    (step : ∀ j, σ → PMF (R j × σ))
    (Y : ProbOracleComp (WidePorts P Sid W L R) α)
    (s : σ) (ρ : DeviceState (Wires.card W) Ref Unit) :
    (ProbOracleComp.runWith (oldHandler base step)
      (((machine (L := L) (R := R) t).host W).link Y)
      (s, zeroExtend ρ (A P Sid + B P))).map Prod.fst =
    (ProbOracleComp.runWith (effectiveHandler t base step) Y ([],s,ρ)).map Prod.fst := by
  unfold Machine.link
  rw [show ((machine (L := L) (R := R) t).host W).init = pure [] from rfl]
  rw [ProbOracleComp.sample_pure, pure_bind, ProbOracleComp.runWith_map, Machine.runWith_runFrom]
  let old := fun q (st : Cache P Sid × Runtime (W ⊕ Scratch P Sid) Ref σ) => (ProbOracleComp.runWith (oldHandler base step)
        (((((machine (L := L) (R := R) t).host W).handle q).run st.1)) st.2).map
        (fun ((r,d),u) => (r,d,u))
  have h := ProbOracleComp.runWith_map_state_of_invariant
    (effectiveHandler t base step) old extend (fun _ => True) (fun _ _ _ _ _ _ => trivial)
    (fun q st _ => host_replay t base step q st) Y ([],s,ρ) trivial
  change _ = ProbOracleComp.runWith old Y (extend ([],s,ρ)) at h
  change (((ProbOracleComp.runWith old Y (extend ([],s,ρ))).map
    (fun (a,b,c) => ((a,b),c))).map (Prod.map Prod.fst id)).map Prod.fst = _
  rw [← h]
  simp only [PMF.map_comp]
  rfl
/-- Replay state agrees with the native bank, and all of its corrections
belong to other sessions. -/
def agrees (t : Sid) (d : Cache P Sid) (publicBank nativeBank : Bank P Sid) : Prop :=
  foreign t d ∧ answer (bankAnswer publicBank) d = bankAnswer nativeBank

omit [DecidableEq Sid] in
theorem agrees_empty (t : Sid) (g : Bank P Sid) : agrees t [] g g := by
  refine ⟨foreign_empty t, ?_⟩
  funext u
  simp [answer, correction, List.lookup]

/-- The native acknowledgement and updated bank after an outside write agree
with the effective handler's update. -/
theorem agrees_outside_program (t : Sid) (C : Finset (Fin 2)) (d : Cache P Sid)
    (publicBank nativeBank : Bank P Sid) (h : agrees t d publicBank nativeBank)
    (c : Caller (Position Sid 2)) (hc : c ∈ outside (held t 2) Position.party C)
    (w : Writes (Value (P := P))) :
    let r := match c with
      | .component ⟨sid,none⟩ =>
        if sid = t then (false,d) else (true,deltaBatch (bankAnswer publicBank) sid w ++ d)
      | _ => (false,d)
    r.1 = (nativeBank.program c w).1 ∧
      agrees t r.2 publicBank (nativeBank.program c w).2 := by
  rcases c with _ | _ | ⟨sid, _ | party⟩
  · exact ⟨rfl,h⟩
  · exact ⟨rfl,h⟩
  · have hs : sid ≠ t := by
      rintro rfl
      exact (Quantum.ProgrammableRO.controller_private sid C).2 hc
    simp only [hs, ↓reduceIte]
    exact ⟨rfl, foreign_prepend _ hs h.1 _, answer_program _ _ _ _ _ h.2⟩
  · exact ⟨rfl,h⟩

omit [DecidableEq Sid] in
/-- If a target-local transition agrees on its new target values and leaves
foreign values unchanged, the current cache still represents the live bank. -/
theorem agrees_target_step (t : Sid) (d : Cache P Sid)
    (publicBefore nativeBefore publicAfter nativeAfter : Bank P Sid)
    (h : agrees t d publicBefore nativeBefore)
    (hpublic : ∀ i x, i ≠ t → publicAfter.lookup (i,x) = publicBefore.lookup (i,x))
    (hnative : ∀ i x, i ≠ t → nativeAfter.lookup (i,x) = nativeBefore.lookup (i,x))
    (htarget : ∀ x, publicAfter.lookup (t,x) = nativeAfter.lookup (t,x)) :
    agrees t d publicAfter nativeAfter := by
  classical
  refine ⟨h.1, funext fun u => ?_⟩
  cases hu : decodeAddress (P := P) (Sid := Sid) u with
  | none =>
    have hx (g : Bank P Sid) : bankAnswer g u = 0 := by
      simp [bankAnswer, Quantum.ProgrammableRO.State.answer,
        Cslib.Quantum.CompressedOracle.typedTableAnswer, hu]
      rfl
    have he := congrFun h.2 u
    simpa [answer, hx] using he
  | some p =>
    obtain ⟨i,x⟩ := p
    have hx (g : Bank P Sid) : bankAnswer g u =
        encodeAnswer (Sid := Sid) x (g.lookup (i,x)) :=
      Quantum.ProgrammableRO.State.answer_some _ g hu
    by_cases hi : i = t
    · subst i
      rw [answer_target _ h.1 _ (by simp [hu]), hx, hx, htarget]
    · have he := congrFun h.2 u
      simp only [answer, Pi.add_apply, hx] at he ⊢
      rwa [hpublic _ _ hi, hnative _ _ hi]
end EchoOT.BatchOT.Global.AuthReceiverReplay
