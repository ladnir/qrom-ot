import EchoOT.Compressed.AsymSizes38

/-! # Row cryptographic premises and unconditional combinatorial laws -/
noncomputable section
namespace EchoOT.BatchOT.FS.Growing38
open EchoOT.BatchOTq Cslib Cslib.Quantum Cslib.Crypto CorruptSender
open Cslib.Crypto.Protocols.UC Cslib.Crypto.Protocols.UC.Quantum
open scoped NNReal
open Filter
open Asym Asym.Narrow
open Turing.MultiTapeTM ComputableInPolyTime

open scoped BigOperators
open Finset
open EchoOT.BatchOT.Passive
open scoped Classical
set_option maxHeartbeats 1800000
set_option maxRecDepth 8192

def tweakEquiv (k : ℕ) : Bits (tail k) ≃ LinearMap.ker (proj k) where
  toFun g := ⟨tweak k g, Fin.cons_zero (α := fun _ : Fin (tail k+1) => ZMod 2) 0 g⟩
  invFun x i := x.val i.succ
  left_inv g := by
    funext i
    exact Fin.cons_succ (α := fun _ : Fin (tail k+1) => ZMod 2) 0 g i
  right_inv x := by
    apply Subtype.ext
    funext i
    refine Fin.cases ?_ (fun j => ?_) i
    · exact (Fin.cons_zero (α := fun _ : Fin (tail k+1) => ZMod 2) 0
        (fun j => x.val j.succ)).trans (show x.val (0 : Fin (tail k+1)) = 0 from x.property).symm
    · exact Fin.cons_succ (α := fun _ : Fin (tail k+1) => ZMod 2) 0 (fun j => x.val j.succ) j

variable (R : Row) (k : ℕ)

def replace (h : ZMod 2) (c : CT k) (v : Tail k) : CT k :=
  if h = 0 then (c.1,v,c.2.2) else (c.1,c.2.1,v)

structure Hiding where
  dist : (params R k).RowPub → (ZMod 2 → (params R k).Key) → ZMod 2 → ℝ
  range : ∀ A K h, dist A K h ∈ Set.Icc (0 : ℝ) 1
  test : ∀ A DU K μ D h (f : (params R k).RowCt → ℝ), (∀ c, 0 ≤ f c) → (∀ c, f c ≤ 1) →
    |average (params R k).encLaw (fun e => f ((params R k).encrypt A DU K μ D e)) -
      average (params R k).encLaw (fun e => 𝔼 v : Tail k,
        f (replace k h ((params R k).encrypt A DU K μ D e) v))| ≤ dist A K h
  τ : ℝ
  nonneg : 0 ≤ τ
  moment : ∀ A (h : ZMod 2) (b : (params R k).Key),
    𝔼 x : (params R k).Key, dist A (fun a => if a = h then x else b) h ^ 2 ≤ τ ^ 2

def rowHiding (C : Hiding R k) : Receiver.Rows.RowHiding (params R k) where
  Tail := Tail k
  replaceTail := replace k
  dist A _ K _ h := C.dist A K h
  dist_nonneg A _ K _ h := (C.range A K h).1
  dist_le_one A _ K _ h := (C.range A K h).2
  test_le := C.test
  replace_label := by
    intro A U K μ μ' D h e v he
    have : h = 0 ∨ h = 1 := (by decide : ∀ x : ZMod 2, x = 0 ∨ x = 1) h
    rcases this with rfl|rfl
    · rw [zero_add] at he
      simp only [params,replace,ite_true,he]
    · rw [show (1:ZMod 2)+1=0 by decide] at he
      simp only [params,replace,one_ne_zero,ite_false,he]
  τ := C.τ
  τ_nonneg := C.nonneg
  mean_sq := by
    intro A U h b Ds
    let _ : Nonempty (params R k).Offset := ⟨(0 : Bits 0)⟩
    simpa using C.moment A h b

theorem both (C : Hiding R k) : BothTails (params R k) (rowHiding R k C) := by
  intro A DU K μ μ' D e v w
  rfl

structure Correct where
  decFail : ℝ
  dec_correct : ∀ (b : (params R k).Row → ZMod 2) (μ : (params R k).Row → ZMod 2 → (params R k).L) (other : (params R k).Row → (params R k).Key),
    (𝔼 A : (params R k).Row → (params R k).RowPub, 𝔼 DU : (params R k).SharedPub, 𝔼 D₀ : (params R k).Offset, 𝔼 D₁ : (params R k).Offset,
      averagePi (params R k).keyLaw fun kc => averagePi (params R k).encLaw fun ec =>
        if ∃ i, (params R k).dec DU ((params R k).secret (kc i))
            ((params R k).encrypt (A i) DU (fun a => if a = b i then (params R k).pubKey (A i) (kc i) else other i)
              (μ i) ((params R k).offset D₀ D₁) (ec i)) (b i) ((params R k).offset D₀ D₁ (b i)) ≠ μ i (b i)
        then (1 : ℝ) else 0) ≤ decFail


attribute [local instance] Check.finite

def sound (C : Correct R k) : (params R k).Sound where
  pi_surjective x := ⟨fun _ => x,rfl⟩
  pad_two x := by
    funext i
    exact (by decide : ∀ t : ZMod 2, t + t = 0) (x i)
  tweakEquiv := tweakEquiv k
  tweak_eq _ := rfl
  F := Check.FieldAt (rows k) (checks k)
  k := 1
  m := checks k
  checkEquiv := Equiv.refl _
  pack := Check.pack _ _
  pack_injective := Check.inj _ _
  points := Check.points _ _
  points_injective := (Check.points _ _).injective
  checkWords := Check.words _ _
  column_eq g j := funext fun i => (Check.coeff _ _ g j i).symm
  s := k
  rowSplit := rowSplit k
  output := Matrix.family (n k) k
  outRow_eq _ _ _ := rfl
  decFail := C.decFail
  dec_correct := C.dec_correct

end EchoOT.BatchOT.FS.Growing38
