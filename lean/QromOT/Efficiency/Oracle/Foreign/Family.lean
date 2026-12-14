import QromOT.Security.FiatShamir.FSSeededOracles
import QromOT.Global.Authenticated.Tables

/-! # One bounded-independence family for the entire auxiliary bank

The session identifier is an input to each component hash. There is one
component per value type, independent of the number of sessions. In
particular the seed has no array indexed by the session space.
-/
noncomputable section

namespace QromOT.BatchOT.Global.ForeignSeed
open Cslib Cslib.Quantum QromOT.BatchOTq FS.Seeded AuthenticatedLayout
open scoped BigOperators

abbrev Kind := Dom ⊕ Option Bool

abbrev Arg (P : Params) : Kind → Type
  | .inl d => P.In d
  | .inr none => P.Packet
  | .inr (some false) => P.Flight1
  | .inr (some true) => FS.Digests P

abbrev Result (P : Params) : Kind → Type
  | .inl d => P.Out d
  | .inr none => BitVec P.wb
  | .inr (some false) => BitVec P.wb
  | .inr (some true) => P.Seed

instance (P : Params) (i : Kind) : Fintype (Arg P i) := by
  rcases i with d | (_ | (_ | _)) <;> infer_instance
instance (P : Params) (i : Kind) : DecidableEq (Arg P i) := by
  rcases i with d | (_ | (_ | _)) <;> infer_instance
instance (P : Params) (i : Kind) : Fintype (Result P i) := by
  rcases i with d | (_ | (_ | _)) <;> infer_instance

abbrev Cell (P : Params) (Sid : Type) := Σ i : Kind, Sid × Arg P i
abbrev Flat (P : Params) (Sid : Type) := (a : Cell P Sid) → Result P a.1
abbrev Val (P : Params) (Sid : Type) (x : Sid × Key P) := Value x.2
abbrev Bank (P : Params) (Sid : Type) := TableRegister.Table (Val P Sid)

variable {P : Params} {Sid : Type}

def cell : Sid × Key P → Cell P Sid
  | (s, ⟨.main, ⟨d,x⟩⟩) => ⟨.inl d,s,x⟩
  | (s, ⟨.bind,x⟩) => ⟨.inr none,s,x⟩
  | (s, ⟨.first,x⟩) => ⟨.inr (some false),s,x⟩
  | (s, ⟨.challenge,x⟩) => ⟨.inr (some true),s,x⟩

def reshape : Flat P Sid ≃ Bank P Sid where
  toFun f
    | (s, ⟨.main, ⟨d,x⟩⟩) => f ⟨.inl d,s,x⟩
    | (s, ⟨.bind,x⟩) => f ⟨.inr none,s,x⟩
    | (s, ⟨.first,x⟩) => f ⟨.inr (some false),s,x⟩
    | (s, ⟨.challenge,x⟩) => f ⟨.inr (some true),s,x⟩
  invFun t
    | ⟨.inl d,s,x⟩ => t (s, ⟨.main, ⟨d,x⟩⟩)
    | ⟨.inr none,s,x⟩ => t (s, ⟨.bind,x⟩)
    | ⟨.inr (some false),s,x⟩ => t (s, ⟨.first,x⟩)
    | ⟨.inr (some true),s,x⟩ => t (s, ⟨.challenge,x⟩)
  left_inv f := by funext ⟨i,s,x⟩; rcases i with d | (_ | (_ | _)) <;> rfl
  right_inv t := by funext ⟨s,h,x⟩; cases h <;> rfl

theorem reshape_local (t u : Flat P Sid) (x : Sid × Key P) (h : t (cell x) = u (cell x)) :
    reshape t x = reshape u x := by
  rcases x with ⟨s,h',x⟩
  cases h' <;> exact h

abbrev Hashes (P : Params) (Sid : Type) :=
  (i : Kind) → PolyHash (Sid × Arg P i) (Result P i)

abbrev Seed (H : Hashes P Sid) (k : ℕ) := (i : Kind) → (H i).Seed k

def table (H : Hashes P Sid) {k : ℕ} (c : Seed H k) : Bank P Sid :=
  reshape (sigmaFamily (fun i => (H i).hash) c)

variable [Session Sid] [DecidableEq Sid] [Nonempty P.Seed]

omit [DecidableEq Sid] in
/-- Existence for finite parameters. A work bound additionally needs efficient encodings. -/
theorem exists_hashes (hout : ∀ d, Nonempty (P.Out d)) : Nonempty (Hashes P Sid) := by
  classical
  have hn : ∀ i : Kind, Nonempty (Result P i) := by
    rintro (d | (_ | (_ | _)))
    · exact hout d
    all_goals infer_instance
  exact ⟨fun i => Classical.choice (PolyHash.nonempty _ _)⟩

theorem fools (H : Hashes P Sid) (hout : ∀ d, Nonempty (P.Out d)) (k : ℕ) :
    FoolsLocal (Val := Val P Sid) k (table H (k := k)) := by
  classical
  have hn : ∀ i : Kind, Nonempty (Result P i) := by
    rintro (d | (_ | (_ | _)))
    · exact hout d
    all_goals infer_instance
  have h := fools_sigma (α := fun i => Sid × Arg P i) (β := Result P)
    (fun i => (H i).independent k)
  intro s hs f hf
  refine (h (s.image cell) (Finset.card_image_le.trans hs) (fun t => f (reshape t)) ?_).trans ?_
  · intro t u htu
    exact hf _ _ fun x hx => reshape_local t u x (htu _ (Finset.mem_image_of_mem _ hx))
  · exact Fintype.expect_equiv reshape _ _ fun _ => rfl

end QromOT.BatchOT.Global.ForeignSeed
