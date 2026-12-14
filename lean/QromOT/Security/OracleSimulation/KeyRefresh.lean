module

public import QromOT.Security.OracleSimulation.Writes
public import QromOT.Security.Sender.Key.Red

/-!
# The main oracle of the active key reduction

The initial challenge and nonce specify a local partial write. Before refresh, other addresses
use the base oracle. After refresh, addresses at the disclosed seed use an independent oracle.
On a coherent input the three contributions compose as XOR gates, including on invalid codes.
-/

@[expose] public section

namespace QromOT.BatchOTq.Compact

open QromOT.BatchOT QromOT.BatchOT.CorruptSender Cslib.Quantum Cslib.Quantum.CompressedOracle
open Cslib.Crypto.Protocols.UC.Quantum.RoutedOracle

variable {P : Params}

/-- On its own chosen branch the reduction knows the key coins. The challenge key is used
on the opposite branch. The setup row used in the key computation is itself programmed. -/
def activeWrite (n : FirstNonce P) (b : P.Row → ZMod 2) (k : P.Row × ZMod 2 → P.KeyCoins)
    (ch : Lattice.Challenge P) (x : P.Addr) : Option (P.Val x) :=
  let keys := fun i a => if a = b i then P.pubKey (ch i).1 (k (i,a)) else (ch i).2
  (firstWrite (firstFlight n) (firstPads n) keys x).or (setupWrite (fun i => (ch i).1) x)

/-- The reduced world's actual eager table at the challenge boundary. -/
theorem activeBuild_table (d : Sender.Key.Pre P) (ch : Lattice.Challenge P) :
    (Sender.Key.build d ch).1.T = fun x => (activeWrite d.n d.b d.k ch x).getD (d.T₀ x) := by
  change programFirst (withSetup d.T₀ (fun i => (ch i).1)) (firstFlight d.n) (firstPads d.n)
    (fun i a => if a = d.b i then P.pubKey (ch i).1 (d.k (i,a)) else (ch i).2) = _
  rw [programFirst_eq_patch, withSetup_eq_patch]
  funext x
  dsimp only [activeWrite]
  cases firstWrite (firstFlight d.n) (firstPads d.n) _ x <;> rfl

/-- A compact expression for all post-refresh main queries. The seed slice has priority over
the programmed cells, so this algebraic identity also covers overlapping writes. -/
theorem route_refresh_write {X : Type} {V : X → Type} {a w : ℕ}
    (enc : (x : X) → V x ↪ (Fin w → Bool)) (addr : (Fin a → Bool) → Option X)
    (slice : X → Bool) (write : (x : X) → Option (V x)) (fresh base : (x : X) → V x) :
    xorGate (writeAnswer enc addr (fun x => if slice x then none else write x)) *
      xorGate (typedTableAnswer enc (routedAddr addr (fun x => !slice x)) fresh) *
      xorGate (typedTableAnswer enc (routedAddr addr (fun x => slice x || (write x).isSome)) base) =
    xorGate (typedTableAnswer enc addr
      (fun x => if slice x then fresh x else (write x).getD (base x))) := by
  have add_false (v : Bool) : v + false = v := by cases v <;> rfl
  have false_add (v : Bool) : false + v = v := by cases v <;> rfl
  rw [xorGate_mul, xorGate_mul]
  apply congrArg xorGate
  funext c i
  simp only [Pi.add_apply, typedTableAnswer_routedAddr]
  cases h : addr c with
  | none => simp [writeAnswer, typedTableAnswer, h]; rfl
  | some x =>
    cases hs : slice x <;> cases hw : write x <;>
      simp [writeAnswer, typedTableAnswer, h, hs, hw, add_false, false_add]

/-- The predicate-only route gives exactly the gate of the audited refresh following the
first activation's program. -/
theorem active_refresh_gate (d : Sender.Key.Pre P) (ch : Lattice.Challenge P) :
    let addr := decode P.Addr
    let slice := fun x : P.Addr => decide (Params.seedOf x = some d.ρ)
    let wr := activeWrite d.n d.b d.k ch
    xorGate (writeAnswer (mainEnc P) addr (fun x => if slice x then none else wr x)) *
      xorGate (typedTableAnswer (mainEnc P) (routedAddr addr (fun x => !slice x)) d.v) *
      xorGate (typedTableAnswer (mainEnc P) (routedAddr addr
        (fun x => slice x || (wr x).isSome)) d.T₀) =
    xorGate (typedTableAnswer (mainEnc P) addr
      (Sender.refreshT d.ρ (Sender.Key.build d ch).1.T (some d.v))) := by
  dsimp only
  rw [route_refresh_write, activeBuild_table]
  congr 2
  funext x
  simp [Sender.refreshT, Finset.piecewise, Params.seedSlice]

end QromOT.BatchOTq.Compact
