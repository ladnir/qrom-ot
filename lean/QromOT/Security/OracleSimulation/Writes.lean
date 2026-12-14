module

public import QromOT.Security.OracleSimulation.Common
public import QromOT.Algebra.Sender.Games

/-!
# Oracle writes in the key-game reductions

Flight one programs two H cells and two F cells per row. The key challenge also fixes each
setup row. Both writes can be answered directly from the challenge and the flight coins.
Flight three additionally replaces a seed slice with an independent oracle. At a decoded
address the seed test decides which oracle to query, without enumerating the slice.
-/

@[expose] public section

namespace QromOT.BatchOTq.Compact

open QromOT.BatchOT Cslib.Quantum Cslib.Quantum.CompressedOracle
open Cslib.Crypto.Protocols.UC.Quantum.RoutedOracle

variable {P : Params}

/-- The first flight's partial table, computed directly at a queried address. -/
def firstWrite (f : P.Flight1) (z : P.Row → ZMod 2 → P.Pad) (K : P.Row → ZMod 2 → P.Key) :
    (x : P.Addr) → Option (P.Val x)
  | ⟨.addrH, (i, a, t, d)⟩ =>
    if t = (f i).1 ∧ d = (f i).2 a then some (z i a + (f i).2 (a + 1)) else none
  | ⟨.addrF, (i, a, t)⟩ => if t = z i a then some (K i a - (f i).1) else none
  | _ => none

/-- The challenge supplies one public key row at each setup-row address. -/
def setupWrite (A : P.Row → P.RowPub) : (x : P.Addr) → Option (P.Val x)
  | ⟨.setupRow, i⟩ => some (A i)
  | _ => none

theorem programFirst_eq_patch (T : P.Table) (f : P.Flight1) (z : P.Row → ZMod 2 → P.Pad)
    (K : P.Row → ZMod 2 → P.Key) :
    programFirst T f z K = fun x => (firstWrite f z K x).getD (T x) := by
  funext ⟨d, x⟩
  cases d with
  | addrH => rcases x with ⟨i, a, t, e⟩; simp only [programFirst, firstWrite]; split <;> rfl
  | addrF => rcases x with ⟨i, a, t⟩; simp only [programFirst, firstWrite]; split <;> rfl
  | _ => rfl

theorem withSetup_eq_patch (T : P.Table) (A : P.Row → P.RowPub) :
    CorruptSender.withSetup T A = fun x => (setupWrite A x).getD (T x) := by
  funext ⟨d, x⟩
  cases d <;> rfl

/-- Encoding a partial write gives the local contribution to the XOR gate. -/
noncomputable def writeAnswer {X : Type} {V : X → Type} {a w : ℕ}
    (enc : (x : X) → V x ↪ (Fin w → Bool)) (addr : (Fin a → Bool) → Option X)
    (write : (x : X) → Option (V x)) (c : Fin a → Bool) : Fin w → Bool :=
  match addr c with
  | none => fun _ => false
  | some x => match write x with
    | none => fun _ => false
    | some v => enc x v

/-- A routed background query and the local partial write implement the overwritten table. -/
theorem write_gate {X : Type} {V : X → Type} {a w : ℕ}
    (enc : (x : X) → V x ↪ (Fin w → Bool)) (addr : (Fin a → Bool) → Option X)
    (write : (x : X) → Option (V x)) (base : (x : X) → V x) :
    xorGate (writeAnswer enc addr write) *
      xorGate (typedTableAnswer enc (routedAddr addr (fun x => (write x).isSome)) base) =
    xorGate (typedTableAnswer enc addr (fun x => (write x).getD (base x))) := by
  rw [xorGate_mul]
  apply congrArg xorGate
  funext c i
  simp only [Pi.add_apply, typedTableAnswer_routedAddr]
  cases h : addr c with
  | none => simp only [writeAnswer, typedTableAnswer, h]; rfl
  | some x =>
    cases hw : write x <;> simp [writeAnswer, typedTableAnswer, h, hw] <;> rfl

/-- The fresh-slice gate reads the independent backend precisely at addresses with seed ρ. -/
theorem refresh_gate (ρ : P.Seed) (fresh base : P.Table) :
    let addr := decode P.Addr
    let sel := fun x : P.Addr => decide (Params.seedOf x = some ρ)
    xorGate (typedTableAnswer (mainEnc P) (routedAddr addr (fun x => !sel x)) fresh) *
      xorGate (typedTableAnswer (mainEnc P) (routedAddr addr sel) base) =
    xorGate (typedTableAnswer (mainEnc P) addr ((P.seedSlice ρ).piecewise fresh base)) := by
  dsimp only
  rw [overlay_gate]
  congr 2
  funext x
  simp [Finset.piecewise, Params.seedSlice]

end QromOT.BatchOTq.Compact
