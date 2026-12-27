module

public import QromOT.Grouped.SaltedMasks
public import QromOT.Grouped.Eight

/-!
# Eight-branch specialization of the fresh mask comparison

One tape yields the head and all eight raw tails. A permutation, chosen
only for the analysis, separates one retained table per group from the
seven discarded tables. Reassembling the eight pads gives exactly the
direct packet computation, including the implicit zero mask.
-/

@[expose] public noncomputable section
namespace QromOT.BatchOT.Grouped.Eight
open Cslib Cslib.Quantum Cslib.Crypto.Protocols.UC Cslib.Crypto.Protocols.UC.Quantum
open MaskBridge SaltedMasks PadSwap
open scoped Classical BigOperators

abbrev Index := Fin 3
abbrev Other := Fin 7
abbrev Vector := Index → Seed
abbrev Bank (G : Type) := G → Digit → Seed → Vector
abbrev Slice (D G : Type) := D × Bank G
abbrev Kept (D G : Type) := D × (G → Seed → Vector)
abbrev Info (H : Type) := H × (Digit → Hint) × Seed
abbrev Observed (D G H : Type) := View (Kept D G) G (Info H)

variable {G H C D W : Type} {a b : ℕ} (order : G → Digit ≃ Option Other)

/-- Split the offset and all tables bearing this salt in one bijection. -/
def separate : Slice D G ≃ Kept D G × (G × Other → Seed → Vector) where
  toFun y := ((y.1, fun i => y.2 i (kept order i)),
    fun j => y.2 j.1 ((order j.1).symm (some j.2)))
  invFun t := (t.1.1, combine order t.1.2 t.2)
  left_inv := by
    intro y
    refine Prod.ext rfl ?_
    funext i a
    obtain ⟨u,rfl⟩ := (order i).symm.surjective a
    cases u <;> simp [combine,kept]
  right_inv := by
    intro t
    refine Prod.ext (Prod.ext rfl ?_) ?_
    · funext i
      simp [kept,combine]
    · funext j
      simp [combine]

/-- The sender's joint draw, before applying the systematic hint split. -/
abbrev Draw (D G C H : Type) := D → G → C → H × (Digit → Raw)

variable (parity : Seed → Parity) (draw : Draw D G C H)

def sample (t : Kept D G) (i : G) (c : C) : Info H × (Other → Seed) :=
  let z := draw t.1 i c
  let parts := fun a => splitTail parity (z.2 a)
  ((z.1, fun a => (parts a).1, (parts (kept order i)).2),
    fun j => (parts ((order i).symm (some j))).2)

def direct (y : Slice D G) (r : G → C) (i : G) (a : Digit) : Vector :=
  y.2 i a ((splitTail parity ((draw y.1 i (r i)).2 a)).2)

def retained (x : Observed D G H) (i : G) := x.1.2 i (x.2 i).2.2

def observe (y : Slice D G) (r : G → C) : Observed D G H :=
  ((separate order y).1, fun i => (sample order parity draw (separate order y).1 i (r i)).1)

theorem reassemble (y : Slice D G) (r : G → C) :
    combine order (retained (observe order parity draw y r))
      (FreshPad.read (fun j : G × Other =>
        (sample order parity draw (separate order y).1 j.1 (r j.1)).2 j.2)
        (separate order y).2) = direct parity draw y r := by
  funext i a
  obtain ⟨u,rfl⟩ := (order i).symm.surjective a
  cases u <;> simp [combine, retained, observe, sample, direct, separate, kept, FreshPad.read]

/-- Only cells at this salt and a discarded branch go through the table
comparison. The caller supplies the answers at all other addresses. -/
def select (dec : Word a → Option ((G × Digit) × Seed)) (u : Word a) :
    Option ((G × Other) × Seed) := do
  let ((i,j),k) ← dec u
  let o ← order i j
  return ((i,o),k)

variable (dec : Word a → Option ((G × Digit) × Seed))
    (enc : G × Digit → Seed → Vector → Word b)
    (Δ Γ : Observed D G H → Seed) (Z : Observed D G H → Test G Digit Index Seed a b W)

def stage : Stage G Digit Other Index Seed Seed (Kept D G) (Info H) C (Slice D G) W a b where
  order := order
  split := separate order
  sample := sample order parity draw
  decode := select order dec
  encode := fun j => enc (j.1,(order j.1).symm (some j.2))
  fixed := retained
  zeroMask := fun _ => 0
  difference := Δ
  tweak := Γ
  test := Z

/-- Supply retained cells through the residual answer at each public
query. A query at a discarded address is answered by the separate bank.
The equality is pointwise on all bit strings, including invalid addresses. -/
def residual (t : Kept D G) (rest : Query a b) (u : Word a) : Word b :=
  match dec u with
  | none => rest u
  | some ((i,j),k) => enc (i,j) k (t.2 i k)

theorem answer_eq (y : Slice D G) (rest : Query a b) :
    answer (select order dec) (fun j => enc (j.1,(order j.1).symm (some j.2)))
      (separate order y).2 (residual dec enc (separate order y).1 rest) =
    answer dec enc (fun j => y.2 j.1 j.2) rest := by
  funext u
  cases he : dec u with
  | none => simp [answer,select,he,residual]
  | some v =>
    obtain ⟨⟨i,j⟩,k⟩ := v
    obtain ⟨v,rfl⟩ := (order i).symm.surjective j
    cases v <;> simp [answer,select,he,residual,separate,kept]

variable [Fintype G] (π : Seed →ₗ[ZMod 2] ZMod 2)

/-- Equality of the entire continuation, for every salt slice and tape. -/
theorem respond_eq (sim : Bool) (y : Slice D G) (r : G → C) :
    let s := stage order parity draw dec enc Δ Γ Z
    let x := observe order parity draw y r
    let v := direct parity draw y r
    s.respond id π sim y r =
      SaltQuery.initial s.decode s.encode (separate order y).2
        (Z x (MaskTranslation.masks id 0 v ((if sim then Γ else Δ) x))
          (MaskTranslation.slots π 0 v (Δ x + Γ x))) := by
  intro s x v
  dsimp only [s, x, v, Stage.respond, Stage.program, side, caller, stage]
  rw [← reassemble order parity draw y r]
  rfl


variable [Wires W] [Fintype H] [Fintype C] [Fintype D] [Nonempty D]
  {R : Type} [Fintype R] [DecidableEq R]

set_option synthInstance.maxSize 2000 in
/-- The fresh-slice bound for a joint head and eight tails. -/
theorem bound (coins : G → PMF C) (ρ : Init W R)
    (ho : ∀ x, π (Δ x + Γ x) = 1)
    {q : ℕ} (hq : ∀ x m l, OracleComp.IsCostBounded
      (portCost (fun _ : Query a b => 1)) (Z x m l) q) :
    let s := stage order parity draw dec enc Δ Γ Z
    let score (sim : Bool) := 𝔼 y, average (Cslib.Probability.PMF.pi (α := fun _ : G => C) coins)
      (fun r => SaltQuery.score ρ (s.respond id π sim y r))
    |score false - score true| ≤ s.cost coins q := by
  exact (stage order parity draw dec enc Δ Γ Z).bound id π coins rfl ho hq ρ

end QromOT.BatchOT.Grouped.Eight
