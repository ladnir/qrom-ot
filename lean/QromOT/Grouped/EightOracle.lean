module

public import QromOT.Grouped.EightProtocol
public import QromOT.Grouped.Cells
public import CslibFrontier.Languages.Probabilistic.Oracle.Interaction
public import Mathlib.Data.FinEnum

/-! # Domain separation for the single-head protocol

Every pad is a separate address, including its salt, group, branch and seed.
A check cell holds the coins used to generate the check matrix. -/

@[expose] public noncomputable section
namespace QromOT.BatchOT.Grouped.Eight
open Cslib Protocol QromOT.BatchOT.Grouped.Eight.Ring
set_option synthInstance.maxSize 3000
set_option maxHeartbeats 900000

structure Suite where
  G : Type
  J : Type
  SK : Type
  CheckCoins : Type
  n : ℕ
  [groups : Fintype G]
  [groupDec : DecidableEq G]
  [checks : Fintype J]
  [checkDec : DecidableEq J]
  [checkFinite : Fintype CheckCoins]
  [checkNonempty : Nonempty CheckCoins]
  pub : Matrix → SK → Triple
  decode : R × R → SK → Head → Hint → FieldVector → Seed
  parity : Seed → Parity
  π : Seed →ₗ[Bit] Bit
  one : Seed
  odd : π one = 1
  columns : CheckCoins → J → G × Index → Bit
  B : Bits n → Fin n → G × Index → Bit

attribute [instance] Suite.groups Suite.groupDec Suite.checks Suite.checkDec
  Suite.checkFinite Suite.checkNonempty

namespace Suite
variable (S : Suite)

abbrev TapeR := Receiver S.G S.SK S.n
abbrev TapeS := Sender S.G
abbrev KeysMsg := First S.G
abbrev ReplyMsg := Response S.G S.J
abbrev InputPairs := Fin S.n → Bit → Msg

inductive Purpose where
  | matrix | offset | inner | outer | shift | pad | check | tweak | tag | output
  | first | bind | challenge
  deriving DecidableEq, Fintype

instance bodyFinite : Fintype (Body S.G) :=
  Fintype.ofEquiv (Nonce × Salt × (S.G → Head) × (S.G → Digit → Hint) ×
    (S.G → {a : Digit // a ≠ 0} → Vector))
    ⟨fun (ξ,η,h,t,m) => ⟨ξ,η,h,t,m⟩,fun l => (l.ξ,l.η,l.heads,l.hints,l.masks),
      fun _ => rfl,fun _ => rfl⟩

abbrev Input : Purpose → Type
  | .matrix => S.G
  | .offset => Unit
  | .inner => S.G × Digit × Triple × Pad
  | .outer => S.G × Digit × Pad
  | .shift => Nonce × Digit
  | .pad => Nonce × S.G × Digit × Seed
  | .check | .tweak => Challenge
  | .tag => Salt × Challenge × S.J × Bit × Seed
  | .output => Salt × Fin S.n × Bit × Seed
  | .first => S.KeysMsg
  | .bind => Body S.G
  | .challenge => Digest × Digest

abbrev Answer : Purpose → Type
  | .matrix => Matrix
  | .offset => R × R
  | .inner => Pad
  | .outer => Triple
  | .shift => FieldVector
  | .pad => Vector
  | .check => S.CheckCoins
  | .tweak => {x : Seed // S.π x = 0}
  | .tag => Bit
  | .output => Msg
  | .first | .bind => Digest
  | .challenge => Challenge

abbrev Address := Σ d, S.Input d
abbrev Value (x : S.Address) := S.Answer x.1
abbrev Book := (x : S.Address) → S.Value x
abbrev Code := ProbOracleComp S.Value

instance inputFinite (d : Purpose) : Fintype (S.Input d) := by
  cases d <;> simp only [Input] <;> infer_instance

instance inputDec (d : Purpose) : DecidableEq (S.Input d) := Classical.typeDecidableEq _

instance valueFinite (x : S.Address) : Fintype (S.Value x) := by
  obtain ⟨d,x⟩ := x
  cases d <;> simp only [Value,Answer] <;> infer_instance

instance valueInhabited (x : S.Address) : Nonempty (S.Value x) := by
  obtain ⟨d,x⟩ := x
  cases d <;> simp only [Value,Answer] <;> first | exact ⟨⟨0,map_zero S.π⟩⟩ | infer_instance

def cells (i : S.G) : Cells Digit Triple Pad S.Address S.Value where
  h a x := ⟨.inner,i,a,x⟩
  f a x := ⟨.outer,i,a,x⟩
  h_inj := by rintro ⟨a,x⟩ ⟨b,y⟩ e; simpa [Function.uncurry] using e
  f_inj := by rintro ⟨a,x⟩ ⟨b,y⟩ e; simpa [Function.uncurry] using e
  disjoint := by intros; intro h; cases h
  read
    | ⟨.inner,_⟩, v => v
    | _, _ => 0
  read_bij := fun _ _ => Function.bijective_id
  key _ _ := Equiv.refl _

variable {S}
def table (t : S.Book) : Table S.G S.J S.n where
  matrix i := t ⟨.matrix,i⟩
  offset := t ⟨.offset,()⟩
  outer i a z := t ⟨.outer,i,a,z⟩
  inner i a k l := t ⟨.inner,i,a,k,l⟩
  shifts ξ a := t ⟨.shift,ξ,a⟩
  pads ξ i a x := t ⟨.pad,ξ,i,a,x⟩
  first k := t ⟨.first,k⟩
  bind L := t ⟨.bind,L⟩
  challenge d h := t ⟨.challenge,d,h⟩
  tweak ρ := (t ⟨.tweak,ρ⟩).val
  checks ρ := S.columns (t ⟨.check,ρ⟩)
  tag η ρ j b x := t ⟨.tag,η,ρ,j,b,x⟩
  output ζ j b x := t ⟨.output,ζ,j,b,x⟩

theorem even (t : S.Book) (ρ : Challenge) : S.π ((table t).tweak ρ) = 0 :=
  (t ⟨.tweak,ρ⟩).property

end Suite
end QromOT.BatchOT.Grouped.Eight
