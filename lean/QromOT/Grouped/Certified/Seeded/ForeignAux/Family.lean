import QromOT.Grouped.Certified.Seeded.ForeignAux.Local

/-! # One seeded polynomial per purpose for the foreign table

The foreign table of the sender test is `B : Base S Sid = (p : Sid × S.Address) → S.Value p.2`,
one row per session. As in the binary development (`Global.ForeignSeed`), the session identifier
is an input to each component hash: there is one polynomial hash per purpose `d`, with input
`Sid × S.Input d` and answer `S.Answer d`, and the seed has no array indexed by the session space.

* `foreignTable h c (t, ⟨d, x⟩) = (h d).hash (c d) (t, x)`.
* `foreign_fools`: with `k` coefficients per field component the family fools every function of at
  most `k` entries of `B` exactly (`FS.Seeded.fools_sigma` through the bijection `reshape`).
-/
noncomputable section
namespace QromOT.BatchOT.Grouped.Lattice.Certified.Seeded
open Cslib Cslib.Quantum Cslib.Crypto.Protocols.UC.Quantum
open QromOT.BatchOT.Grouped.Shape QromOT.BatchOT.Grouped.Shape.Encoding FS.Seeded

variable {P : Params} (S : Shape P) (Sid : Type)

/-- One polynomial hash per purpose, on the session and the purpose's input. -/
abbrev ForeignHashes := (d : Purpose) → PolyHash (Sid × S.Input d) (S.Answer d)

variable {S Sid}

/-- A seed of `k` coefficients per field component, for every purpose. -/
abbrev ForeignSeed (h : ForeignHashes S Sid) (k : ℕ) := (d : Purpose) → (h d).Seed k

/-- The foreign table as a table over `Σ d, Sid × S.Input d`. -/
abbrev Flat (S : Shape P) (Sid : Type) := (a : Σ d, Sid × S.Input d) → S.Answer a.1

/-- The foreign cell of `(t, ⟨d, x⟩)`. -/
def cell (p : Sid × S.Address) : Σ d, Sid × S.Input d := ⟨p.2.1, p.1, p.2.2⟩

/-- The two presentations of a foreign table. -/
def reshape : Flat S Sid ≃ Base S Sid where
  toFun f p := f (cell p)
  invFun t a := t (a.2.1, ⟨a.1, a.2.2⟩)
  left_inv _ := rfl
  right_inv _ := rfl

/-- The seeded foreign table. -/
def foreignTable (h : ForeignHashes S Sid) {k : ℕ} (c : ForeignSeed h k) : Base S Sid :=
  reshape (sigmaFamily (fun d => (h d).hash) c)

theorem foreignTable_apply (h : ForeignHashes S Sid) {k : ℕ} (c : ForeignSeed h k)
    (t : Sid) (d : Purpose) (x : S.Input d) :
    foreignTable h c (t, ⟨d, x⟩) = (h d).hash (c d) (t, x) := rfl

variable [Fintype Sid] [DecidableEq Sid]

omit [DecidableEq Sid] in
variable (S Sid) in
/-- Existence for finite parameters (`PolyHash.nonempty`); `ForeignPoly.lean` gives the explicit
binary-field family of the growing instance. -/
theorem exists_foreignHashes (hn : ∀ d, Nonempty (S.Answer d)) : Nonempty (ForeignHashes S Sid) :=
  ⟨fun d => have := hn d; Classical.choice (PolyHash.nonempty _ _)⟩

/-- **The seeded foreign table with `k` coefficients fools every function of `k` entries.** -/
theorem foreign_fools (h : ForeignHashes S Sid) (k : ℕ) :
    FoolsLocal (Val := fun p : Sid × S.Address => S.Value p.2) k (foreignTable h (k := k)) := by
  classical
  have ne (d : Purpose) : Nonempty (S.Answer d) := ⟨(h d).digest fun _ => 0⟩
  have e := fools_sigma (α := fun d => Sid × S.Input d) (β := S.Answer)
    (D := fun d => (h d).Seed k) (fun d => (h d).independent k)
  intro s hs f hf
  refine (e (s.image cell) (Finset.card_image_le.trans hs) (fun t => f (reshape t)) ?_).trans ?_
  · intro t u htu
    exact hf _ _ fun x hx => htu _ (Finset.mem_image_of_mem _ hx)
  · exact Fintype.expect_equiv reshape _ _ fun _ => rfl

end QromOT.BatchOT.Grouped.Lattice.Certified.Seeded
