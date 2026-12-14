import EchoOT.BatchOT.Global.HashPorts

/-! # Sequential lending to the native Fiat--Shamir hash ports -/

noncomputable section
namespace EchoOT.BatchOT.Global.NativeSequence
open Cslib Cslib.Quantum Cslib.Crypto.Protocols.UC Cslib.Crypto.Protocols.UC.Quantum
open EchoOT.BatchOTq FS
open OracleComp.IsCostBounded

variable {P : Params} {W : Type}

/-- Caller operations other than the native hash evaluations are unitary. -/
structure Unitary (W : Type) where
  arity : ℕ
  wires : Fin arity ↪ W
  gate : Gate arity

def Unitary.op (u : Unitary W) : QOp W := ⟨u.arity,u.wires,.unitary u.gate⟩

abbrev Ports (P : Params) (W : Type) :=
  QPorts W (FS.lend P) (fun _ => Option (FS.Message P))

abbrev Device (W : Type) := QPorts W (fun _ : Empty => Empty) OracleSpec.empty

/-- The caller supplies the native port registers and a unitary on either side of each call.
The foreign operation belongs to the caller and takes place after all four local calls. -/
structure Routing (P : Params) (W : Type) where
  lend : (h : HashPort) → FS.lend P (h.command P) ↪ W
  enter : HashPort → Unitary W
  leave : HashPort → Unitary W
  foreign : Unitary W

def order : List HashPort := [.main,.bind,.first,.challenge]

private def localCall (R : Routing P W) (h : HashPort) :
    ProbOracleComp (Ports P W) (Option (FS.Message P)) :=
  ProbOracleComp.query (spec := Ports P W) (.inr ⟨h.command P, R.lend h⟩)

def device {ι : Type} {L Q : ι → Type} (u : Unitary W) :
    ProbOracleComp (QPorts W L Q) Unit :=
  ProbOracleComp.query (spec := QPorts W L Q) (.inl u.op)

/-- Each pair of caller operations wraps one ordinary lent-wire import. The next instruction
does not depend on the response. The returned list permits inspecting every response. -/
def run (R : Routing P W) : List HashPort → ProbOracleComp (Ports P W) (List (Option (FS.Message P)))
  | [] => device R.foreign >>= fun _ => pure []
  | h :: hs => do
    device (R.enter h)
    let r ← localCall R h
    device (R.leave h)
    let rs ← run R hs
    pure (r :: rs)

private def resolve (q : FS.Query P) (e : FS.lend P q ↪ W) :
    Empty ⊕ FS.lend P q ↪ W :=
  (Equiv.emptySum Empty _).toEmbedding.trans e

def nativeOp (R : Routing P W) (st : FS.State P) (h : HashPort) : Unitary W :=
  ⟨h.inputBits P + h.outputBits P, (h.wires P).trans (resolve _ (R.lend h)),
    xorGate (h.answer P st)⟩

/-- Actual real-network substitution with the native handler placed on the lent registers.
On a sequence of hash calls the handler does not change the local network state. -/
def realHandler (C : Finset (Fin 2)) (st : FS.State P) :
    (q : QOp W ⊕ (Σ g : FS.Query P, FS.lend P g ↪ W)) →
      ProbOracleComp (Device W) ((Ports P W) q)
  | .inl op => ProbOracleComp.query (spec := Device W) (.inl op)
  | .inr ⟨q,e⟩ => Prod.fst <$> ProbOracleComp.simulate (wireMap (resolve q e)) (FS.network C q st)

private theorem realHandler_hash (C : Finset (Fin 2)) (st : FS.State P)
    (R : Routing P W) (h : HashPort) :
    realHandler C st (.inr ⟨h.command P,R.lend h⟩) =
      (device (nativeOp R st h) >>= fun _ => pure none) := by
  rw [realHandler, HashPort.network_hash]
  simp [nativeOp, device, Unitary.op, bind_pure_comp, QOp.map]

/-- Resolved form containing the actual native XOR operation in each middle slot. -/
def resolved (R : Routing P W) (st : FS.State P) :
    List HashPort → ProbOracleComp (Device W) (List (Option (FS.Message P)))
  | [] => device R.foreign >>= fun _ => pure []
  | h :: hs => do
    device (R.enter h)
    device (nativeOp R st h)
    device (R.leave h)
    let rs ← resolved R st hs
    pure (none :: rs)

private theorem sim_device (C : Finset (Fin 2)) (st : FS.State P) (u : Unitary W) :
    ProbOracleComp.simulate (realHandler C st) (device (L := FS.lend P)
      (Q := fun _ => Option (FS.Message P)) u) = device (L := fun _ : Empty => Empty)
      (Q := OracleSpec.empty) u := by
  unfold device
  erw [ProbOracleComp.simulate_query]
  rfl

private theorem sim_local (C : Finset (Fin 2)) (st : FS.State P) (R : Routing P W) (h : HashPort) :
    ProbOracleComp.simulate (realHandler C st) (localCall R h) =
      (device (L := fun _ : Empty => Empty) (Q := OracleSpec.empty) (nativeOp R st h)
        >>= fun _ => pure none) := by
  rw [localCall, ProbOracleComp.simulate_query]
  exact realHandler_hash C st R h

theorem run_real (R : Routing P W) (C : Finset (Fin 2)) (st : FS.State P) (hs : List HashPort) :
    ProbOracleComp.simulate (realHandler C st) (run R hs) = resolved R st hs := by
  induction hs with
  | nil =>
    rw [run, resolved, ProbOracleComp.simulate_bind, sim_device]
    congr 1
  | cons h hs ih =>
    rw [run, resolved, ProbOracleComp.simulate_bind, sim_device]
    congr 1
    funext x
    rw [ProbOracleComp.simulate_bind, sim_local, bind_assoc]
    congr 1
    funext y
    rw [pure_bind, ProbOracleComp.simulate_bind, sim_device]
    congr 1
    funext z
    rw [ProbOracleComp.simulate_bind, ih]
    congr 1
open OracleComp in
theorem run_calls (R : Routing P W) (hs : List HashPort) :
    OracleComp.IsQueryBounded (run R hs) (3 * hs.length + 1) := by
  induction hs with
  | nil =>
    unfold run device
    exact (IsCostBounded.query _).bind (m := 0) fun _ => .pure _ 0
  | cons h hs ih =>
    have e : 3 * (h :: hs).length + 1 = 1 + (1 + (1 + ((3 * hs.length + 1) + 0))) := by
      simp [List.length_cons]; omega
    rw [run, e]
    unfold device localCall
    exact (IsCostBounded.query _).bind fun _ => (IsCostBounded.query _).bind fun _ =>
      (IsCostBounded.query _).bind fun _ => ih.bind fun _ => .pure _ 0


/-- Only the four native imports are charged here. Caller quantum operations and private
sampling have zero cost in this particular budget. -/
abbrev hashCost : ℕ ⊕ (QOp W ⊕ (Σ g : FS.Query P, FS.lend P g ↪ W)) → ℕ
  | .inr (.inr _) => 1
  | _ => 0

open OracleComp in
theorem run_hashCalls (R : Routing P W) (hs : List HashPort) :
    OracleComp.IsCostBounded hashCost (run R hs) hs.length := by
  induction hs with
  | nil =>
    unfold run device
    exact (IsCostBounded.query _).bind (m := 0) fun _ => .pure _ 0
  | cons h hs ih =>
    have e : (h :: hs).length = 0 + (1 + (0 + (hs.length + 0))) := by
      simp [Nat.add_comm]
    rw [run, e]
    unfold device localCall
    exact (IsCostBounded.query _).bind fun _ => (IsCostBounded.query _).bind fun _ =>
      (IsCostBounded.query _).bind fun _ => ih.bind fun _ => .pure _ 0

/-- A state-threading interpretation of the real activations on the caller's wires.
Every import is handled by the actual protocol network, including its state transition. -/
abbrev realMachine (C : Finset (Fin 2)) (initial : ProbComp (FS.State P)) :
    Machine (Device W) (Ports P W) where
  State := FS.State P
  init := initial
  handle
    | .inl op => fun s => do
        let a ← ProbOracleComp.query (spec := Device W) (.inl op)
        pure (a,s)
    | .inr ⟨q,e⟩ => fun s => ProbOracleComp.simulate (wireMap (resolve q e)) (FS.network C q s)

private theorem realMachine_device (C : Finset (Fin 2)) (initial : ProbComp (FS.State P))
    (st : FS.State P) (u : Unitary W) :
    (realMachine C initial).runFrom (device (L := FS.lend P)
      (Q := fun _ => Option (FS.Message P)) u) st =
      (device (L := fun _ : Empty => Empty) (Q := OracleSpec.empty) u >>= fun a => pure (a,st)) := by
  unfold device
  erw [Machine.runFrom_query]
  rfl

private theorem realMachine_local (C : Finset (Fin 2)) (initial : ProbComp (FS.State P))
    (st : FS.State P) (R : Routing P W) (h : HashPort) :
    (realMachine C initial).runFrom (localCall R h) st =
      (device (L := fun _ : Empty => Empty) (Q := OracleSpec.empty) (nativeOp R st h)
        >>= fun _ => pure (none,st)) := by
  unfold localCall
  erw [Machine.runFrom_query]
  change ProbOracleComp.simulate (wireMap (resolve _ (R.lend h)))
    (FS.network C (h.command P) st) = _
  rw [HashPort.network_hash]
  simp [nativeOp, device, Unitary.op, QOp.map]

/-- The sequential device program and the state-threaded network run agree exactly,
including the network state at the end of the sequence. -/
theorem run_protocol (R : Routing P W) (C : Finset (Fin 2)) (initial : ProbComp (FS.State P))
    (st : FS.State P) (hs : List HashPort) :
    (realMachine C initial).runFrom (run R hs) st =
      (resolved R st hs >>= fun replies => pure (replies,st)) := by
  induction hs with
  | nil =>
    rw [run, resolved, Machine.runFrom_bind, realMachine_device]
    simp
  | cons h hs ih =>
    rw [run, resolved, Machine.runFrom_bind, realMachine_device]
    simp only [bind_assoc, pure_bind]
    congr 1
    funext a
    rw [Machine.runFrom_bind, realMachine_local]
    simp only [bind_assoc, pure_bind]
    congr 1
    funext b
    rw [Machine.runFrom_bind, realMachine_device]
    simp only [bind_assoc, pure_bind]
    congr 1
    funext c
    rw [Machine.runFrom_bind, ih]
    simp

end EchoOT.BatchOT.Global.NativeSequence
