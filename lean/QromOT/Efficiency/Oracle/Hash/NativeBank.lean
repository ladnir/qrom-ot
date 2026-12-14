import QromOT.Efficiency.Oracle.Hash.Native

namespace QromOT.BatchOT.CertifiedHash
open Cslib Global Global.AuthenticatedLayout

variable {P : Params} {Sid : Type} [Session Sid] [DecidableEq Sid]

/-- Feed precisely the foreign coefficients to the previously checked replacement. -/
def foreignSeedOf {s : ℕ} (sid : Sid ↪ BitString s) (C : Codecs P)
    {k : Bool → ℕ} (seeds : DomainSeed sid C k) :
    ForeignSeed.Seed (foreign sid C) (k true) :=
  fun i _ => seeds (true, i)

omit [Session Sid] in
theorem splitSeedTable_foreign {s : ℕ} (sid : Sid ↪ BitString s) (C : Codecs P)
    (targetSession : Sid) {k : Bool → ℕ} (seeds : DomainSeed sid C k)
    (p : Sid × Key P) (h : p.1 ≠ targetSession) :
    splitSeedTable sid C targetSession seeds p =
      ForeignSeed.table (foreign sid C) (foreignSeedOf sid C seeds) p := by
  unfold splitSeedTable ForeignSeed.table
  apply ForeignSeed.reshape_local
  have hi : (ForeignSeed.cell p).2.1 = p.1 := by
    rcases p with ⟨v, ⟨port, x⟩⟩
    cases port <;> rfl
  rw [hi, ite_eq_right h]
  rfl



/-- The target hash reads from the checked seeded backend coefficients. The bind
backend uses a single field, represented here by its one coordinate component. -/
noncomputable def targetTable {s : ℕ} (sid : Sid ↪ BitString s) (C : Codecs P)
    {k : Bool → ℕ} (seeds : DomainSeed sid C k) : FixedTables.Tables P :=
  let H := target C
  { main := fun x => (H.main x.1).hash (fun _ => seeds (false, .inl x.1)) x.2
    bind := fun x => H.digest (H.out
      (Cslib.Probability.polynomialHash (seeds (false, .inr none)) (H.enc x)))
    first := fun x => H.first.hash (fun _ => seeds (false, .inr (some false))) x
    challenge := fun x => H.challenge.hash (fun _ => seeds (false, .inr (some true))) x }

omit [Session Sid] in
theorem splitSeedTable_target {s : ℕ} (sid : Sid ↪ BitString s) (C : Codecs P)
    (targetSession : Sid) {k : Bool → ℕ} (seeds : DomainSeed sid C k) (x : Key P) :
    splitSeedTable sid C targetSession seeds (targetSession, x) =
      readTables (fun _ : Sid => targetTable sid C seeds) (targetSession, x) := by
  rcases x with ⟨port, x⟩
  cases port with
  | main =>
    rcases x with ⟨d, x⟩
    simp [splitSeedTable, ForeignSeed.reshape, targetTable, readTables, target]
  | bind => simp [splitSeedTable, ForeignSeed.reshape, targetTable,
      readTables, target, FS.Seeded.PolyHash.hash, Coordinates.hash, binary] ; rfl
  | first => simp [splitSeedTable, ForeignSeed.reshape, targetTable, readTables, target]
  | challenge => simp [splitSeedTable, ForeignSeed.reshape, targetTable, readTables, target]

end QromOT.BatchOT.CertifiedHash
