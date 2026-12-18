import QromOT.Grouped.FSRate
import QromOT.Grouped.LatticeParams

/-! # Soundness and dimensions of the growing four-way family -/
noncomputable section
namespace QromOT.BatchOT.Grouped.Lattice
open Cslib Cslib.Crypto QromOT.BatchOTq
open FS.Growing FS.Growing.Regev
open scoped Classical
set_option maxRecDepth 8192
set_option maxHeartbeats 1200000
set_option synthInstance.maxSize 4096

open Shape
variable (k : ℕ)
attribute [local instance] Check.finite

def valid : (batch k).Sound where
  pi_surjective x := ⟨fun _ => x,rfl⟩
  pad_two x := by
    funext i
    exact (by decide : ∀ t : ZMod 2, t + t = 0) (x i)
  tweakEquiv := tweakEquiv k
  tweak_eq _ := rfl
  F := Check.FieldAt (rawRows k) (count k)
  k := 1
  m := count k
  checkEquiv := Equiv.refl _
  pack := Check.pack _ _
  pack_injective := Check.inj _ _
  points := Check.points _ _
  points_injective := (Check.points _ _).injective
  checkWords := Check.words _ _
  column_eq g j := funext fun i => (Check.coeff _ _ g j i).symm
  s := n k
  rowSplit := split k
  output := Matrix.family (n k) (n k)
  outRow_eq _ _ _ := rfl
  decFail := 0
  dec_correct := by
    intro b μ other
    have e (A : (batch k).Row → (batch k).RowPub)
        (u : (batch k).SharedPub) (d d' : (batch k).Offset)
        (kc : (batch k).Row → (batch k).KeyCoins)
        (ec : (batch k).Row → (batch k).EncCoins) :
        ¬ ∃ i, (batch k).dec u ((batch k).secret (kc i))
          ((batch k).encrypt (A i) u
            (fun a => if a = b i then (batch k).pubKey (A i) (kc i) else other i)
            (μ i) ((batch k).offset d d') (ec i)) (b i)
            ((batch k).offset d d' (b i)) ≠ μ i (b i) := by
      rintro ⟨i,h⟩
      exact h (decrypts k (A i) (kc i) (ec i) (μ i) (b i) (other i) u d d')
    simp [averagePi,e]

theorem room (hk : 2 ≤ k) : n k * 6 ≤ 2 ^ (rows k) := by
  induction k, hk using Nat.le_induction with
  | base => decide
  | succ k _ ih =>
    rw [show rows (k+1) = rows k + 2 by unfold rows n; omega,pow_add]
    unfold n at *
    omega

instance values (x : (shape k).Address) : Nonempty ((shape k).Value x) := by
  obtain ⟨d,x⟩ := x
  cases d <;> simp only [Value,Answer,shape,four,batch] <;> infer_instance

instance outputs : Nonempty (batch k).OutSeed := ⟨fun _ _ => 0⟩
instance odd : Nonempty {δ : (batch k).L // (batch k).π δ = 1} := ⟨fun _ => 1,rfl⟩
instance salt : Nonempty (batch k).Salt := ⟨fun _ => 0⟩
instance finalSalt : Nonempty (batch k).OutSalt := ⟨fun _ => 0⟩
instance offset : Nonempty (batch k).Offset := ⟨fun _ => 0⟩
instance matrix : Nonempty (batch k).RowPub := ⟨fun _ => 0⟩
instance shared : Nonempty (batch k).SharedPub := ⟨fun _ => 0⟩
instance seed : Nonempty (batch k).Seed := ⟨fun _ => 0⟩
instance slices : Nonempty (CheckSlice (batch k)) := ⟨(fun _ => 0),(fun _ _ => 0),fun _ _ _ _ => 0⟩
instance axes : Nonempty (shape k).I := ⟨(0 : Fin 2)⟩


end QromOT.BatchOT.Grouped.Lattice
