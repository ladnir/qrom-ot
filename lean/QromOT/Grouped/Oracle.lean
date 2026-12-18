module

public import QromOT.Grouped.Shape
public import QromOT.Grouped.Cells
public import Mathlib.Data.FinEnum

/-! # Typed oracle domains for the grouped four-round protocol -/

@[expose] public section
namespace QromOT.BatchOT.Grouped.Shape

open Layout

inductive Purpose where
  | matrix | shared | inner | outer | pad | check | tweak | tag | output
  | first | bind | challenge
  deriving DecidableEq, Fintype

variable {P : Params} (S : Shape P)

/-- The four messages. The digest covers all ciphertext heads and masks. -/
abbrev First := S.G → Layout.Packet P.Key S.D
abbrev Body := P.Salt × P.Offset × P.Offset × (S.G → S.H → P.RowCt) ×
  (S.G → S.A → S.codec.Extra)
abbrev Response := S.Body × (P.Check → ZMod 2 → ZMod 2)
abbrev Correction (P : Params) := P.Flight5
abbrev Payload (P : Params) := P.Flight6

abbrev Input : Purpose → Type
  | .matrix => S.G
  | .shared => Unit
  | .inner => S.G × S.A × P.Key × P.Pad
  | .outer => S.G × S.A × P.Pad
  | .pad => S.G × S.A × P.L
  | .check | .tweak => P.Seed
  | .tag => P.Salt × P.Seed × P.Check × ZMod 2 × P.L
  | .output => P.OutSalt × Fin P.n × ZMod 2 × P.L
  | .first => S.First
  | .bind => S.Body
  | .challenge => BitVec P.wb × BitVec P.wb

abbrev Answer : Purpose → Type
  | .matrix => P.RowPub
  | .shared => P.SharedPub
  | .inner => P.Pad
  | .outer => P.Key
  | .pad => S.I → P.L
  | .check => P.CheckVal
  | .tweak => P.TweakVal
  | .tag => ZMod 2
  | .output => P.M
  | .first | .bind => BitVec P.wb
  | .challenge => P.Seed

abbrev Address := Σ d, S.Input d
abbrev Value (x : S.Address) := S.Answer x.1
abbrev Table := (x : S.Address) → S.Value x

instance inputFinite (d : Purpose) : Fintype (S.Input d) := by
  cases d <;> simp only [Input] <;> infer_instance

noncomputable instance inputDec (d : Purpose) : DecidableEq (S.Input d) := by
  classical
  cases d <;> simp only [Input] <;> infer_instance

instance valueFinite (x : S.Address) : Fintype (S.Value x) := by
  obtain ⟨d,x⟩ := x
  cases d <;> simp only [Value, Answer] <;> infer_instance

/-- Embedded address cells for one group. All other groups and all
non-address domains remain available to the query algorithm. -/
def cells (i : S.G) : Cells S.A P.Key P.Pad S.Address S.Value where
  h a x := ⟨.inner, i, a, x⟩
  f a x := ⟨.outer, i, a, x⟩
  h_inj := by rintro ⟨a,x⟩ ⟨b,y⟩ e; simpa [Function.uncurry] using e
  f_inj := by rintro ⟨a,x⟩ ⟨b,y⟩ e; simpa [Function.uncurry] using e
  disjoint := by intros; intro h; cases h
  read
    | ⟨.inner, _⟩, v => v
    | _, _ => 0
  read_bij := fun _ _ => Function.bijective_id
  key _ _ := Equiv.refl _

variable {S} (T : S.Table)

def hash (k : S.First) (L : S.Body) : P.Seed :=
  T ⟨.challenge, T ⟨.first,k⟩, T ⟨.bind,L⟩⟩

def pad (i : S.G) (a : S.A) (v : P.L) : S.I → P.L := T ⟨.pad,i,a,v⟩

def gamma (ρ : P.Seed) := P.tweak (T ⟨.tweak,ρ⟩)

def checks (ρ : P.Seed) := P.column (T ⟨.check,ρ⟩)

def tag (η : P.Salt) (ρ : P.Seed) (j : P.Check) (v : ZMod 2) (x : P.L) : ZMod 2 :=
  T ⟨.tag,η,ρ,j,v,x⟩

def output (ζ : P.OutSalt) (j : Fin P.n) (v : ZMod 2) (x : P.L) : P.M :=
  T ⟨.output,ζ,j,v,x⟩

end QromOT.BatchOT.Grouped.Shape
