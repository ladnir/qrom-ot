import QromOT.Grouped.EightOutputMatrix
import QromOT.Grouped.EightSenderBound
import QromOT.Grouped.EightDecodeLive

/-! # Two one-head schedules with explicit checks and extraction -/
noncomputable section
namespace QromOT.BatchOT.Grouped.Eight.Schedule
open Suite.SenderGame Field64 Protocol
open scoped Classical
set_option synthInstance.maxSize 3000
set_option maxHeartbeats 1400000

structure Parameters where
  g : ℕ
  n : ℕ
  k : ℕ
  m : ℕ
  d : ℕ
  shape : (g,n,k,m) = (65,128,4,3456) ∨ (g,n,k,m) = (108,256,6,4864)
  size : n+d = g*3

def small : Parameters := ⟨65,128,4,3456,67,.inl rfl,rfl⟩
def large : Parameters := ⟨108,256,6,4864,68,.inr rfl,rfl⟩

namespace Parameters
variable (p : Parameters)

theorem room : 0 < p.n ∧ p.d ≤ p.n ∧ p.g * 3 ≤ p.k * 64 ∧ p.m ≤ 2^64 := by
  have h := p.shape
  have d := p.size
  simp only [Prod.mk.injEq] at h
  omega

def idx : (Fin p.n ⊕ Fin p.d) ≃ Fin p.g × Index :=
  finSumFinEquiv.trans ((finCongr p.size).trans finProdFinEquiv.symm)

def atWord : Fin p.g × Index ↪ Fin p.k × Fin 64 :=
  finProdFinEquiv.toEmbedding.trans
    ((Fin.castLEEmb p.room.2.2.1).trans finProdFinEquiv.symm.toEmbedding)

def block (i : Fin p.k × Fin 64) : (Fin p.g × Index → Bit) →ₗ[Bit] Bit :=
  if h : ∃ a, p.atWord a = i then LinearMap.proj h.choose else 0

theorem atWord_block (a : Fin p.g × Index) :
    p.block (p.atWord a) = LinearMap.proj a := by
  have h : ∃ b, p.atWord b = p.atWord a := ⟨a,rfl⟩
  rw [block,dite_eq_left h,p.atWord.injective h.choose_spec]

def pack : (Fin p.g × Index → Bit) →ₗ[Bit] (Fin p.k → F64) :=
  LinearMap.pi fun i => ofDualBits.toLinearMap.comp (LinearMap.pi fun j => p.block (i,j))

theorem pack_injective : Function.Injective p.pack := by
  intro x y h
  funext a
  obtain ⟨i,j,e⟩ : ∃ i j, (i,j) = p.atWord a := ⟨_,_,rfl⟩
  have eq := congrFun (ofDualBits.injective (congrFun h i)) j
  change p.block (i,j) x = p.block (i,j) y at eq
  rw [e,atWord_block] at eq
  exact eq

def points : Fin p.m ↪ F64 :=
  Classical.choice (Function.Embedding.nonempty_of_card_le (by
    rw [Fintype.card_fin,card_F64]; exact p.room.2.2.2))

def params : Suite where
  G := Fin p.g
  J := Fin p.m
  SK := Lattice.Tape
  CheckCoins := Fin p.m → F64
  n := p.n
  pub := Lattice.publicKey
  decode := fun o t => BCH.decoder o (Lattice.secret t)
  parity := BCH.parity
  π := pi0
  one := fun _ => 1
  odd := rfl
  columns := Separation.col p.pack p.points
  B := rows p.room.1 p.room.2.1 p.idx

abbrev protocol := BCH.scheme p.params

def checkSpec : CheckSpec p.protocol p.k p.m where
  F := F64
  pack := p.pack
  pack_inj := p.pack_injective
  points := p.points
  points_injective := p.points.injective
  checkEquiv := Equiv.refl _
  checkWords := Equiv.refl _
  column_pack _ _ := rfl

def outputSpec : OutputSpec p.protocol p.d where
  idx := p.idx
  family := output p.room.1 p.room.2.1
  apply := applies p.room.1 p.room.2.1 p.idx

theorem schedule : ScheduleSize p.protocol p.k p.m := by
  change (Fintype.card (Fin p.g),p.n,p.k,p.m) = _ ∨ (Fintype.card (Fin p.g),p.n,p.k,p.m) = _
  rw [Fintype.card_fin]
  exact p.shape

end Parameters
end QromOT.BatchOT.Grouped.Eight.Schedule
