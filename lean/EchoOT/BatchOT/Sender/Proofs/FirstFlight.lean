module

public import EchoOT.BatchOT.Model.Cuts

/-!
# The flight-1 lemmas of the corrupt-sender proof

*Vendored excerpt* of `lean/EchoOT/BatchOT/Sender/Proofs/FirstFlight.lean` (see
`output/sender/vendored-s1a.md`): the import of `Sender.Steps`, `OracleSetPi` and
`Sender.Proofs.Refresh` is replaced by `Model.Cuts`; the sections "Finite averages", the averaged
change of variables `expect_programFirst`, "Games" and "Step 11" (built on the old execution
model) are dropped; `firstCover` states `FirstCellsCover P`, which the old `FirstCover P` unfolds
to. The rest is unchanged.

* `firstCover`: the auxiliary statement A8 (`FirstCellsCover`). An `F` cell
  `⟨addrF, (i, a, z)⟩` lies in `firstCells n` exactly when `z_{i,a}(n) = z`, an `H` cell only
  when, among other conditions, `d_{i,a}(n) = d`; both are fibres of a surjective additive map
  `FirstNonce P →+ P.Pad`, of size `|N| / |Pad|`. Other addresses lie in no set.
* `cellEquiv`: for fixed raw choice `b` and key coins, the map
  `(T, n, K) ↦ (programFirst T …, z_{·,b}(n), d_{·,b}(n), old cell values of T)` is a bijection
  onto `(T', z, d, R)`, under which the flight-1 message of the real receiver on `T'` with pads
  `z, d` is `firstFlight n` (`recvNonce_program`).

Helper definitions and lemmas live in the namespace `FirstFlight`.
-/

@[expose] public section

namespace EchoOT.BatchOT.CorruptSender.Proofs

open Finset
open scoped BigOperators

namespace FirstFlight

/-! ### A8: the cover bound of the flight-1 cells -/

section Cover

variable (P : Params)

/-- The pad `z_{i,a}` of a nonce, as an additive map. -/
def projZ (i : P.Row) (a : ZMod 2) : FirstNonce P →+ P.Pad where
  toFun n := (n i).2.2 a
  map_zero' := rfl
  map_add' _ _ := rfl

/-- The pad `d_{i,a}` of a nonce, as an additive map. -/
def projD (i : P.Row) (a : ZMod 2) : FirstNonce P →+ P.Pad where
  toFun n := (n i).2.1 a
  map_zero' := rfl
  map_add' _ _ := rfl

theorem projZ_surjective (i : P.Row) (a : ZMod 2) : Function.Surjective (projZ P i a) :=
  fun c => ⟨fun _ => (0, fun _ => c, fun _ => c), rfl⟩

theorem projD_surjective (i : P.Row) (a : ZMod 2) : Function.Surjective (projD P i a) :=
  fun c => ⟨fun _ => (0, fun _ => c, fun _ => c), rfl⟩

variable {P}

/-- A fibre of a surjective additive map has `|G| / |H|` elements. -/
theorem card_fiber_le {G H : Type} [AddGroup G] [Fintype G] [AddMonoid H] [Fintype H]
    [DecidableEq H] (f : G →+ H) (hf : Function.Surjective f) (c : H) :
    (univ.filter fun g => f g = c).card ≤ Fintype.card G / Fintype.card H := by
  have hH : 0 < Fintype.card H := Fintype.card_pos_iff.mpr ⟨c⟩
  rw [Nat.le_div_iff_mul_le hH]
  have hall : Fintype.card G = ∑ c' : H, (univ.filter fun g => f g = c').card := by
    rw [← card_univ]
    exact card_eq_sum_card_fiberwise (fun x _ => by simp)
  have heq : ∀ c' : H,
      (univ.filter fun g => f g = c').card = (univ.filter fun g => f g = c).card :=
    fun c' => AddMonoidHom.card_fiber_eq_of_mem_range f (hf c') (hf c)
  rw [hall, sum_congr rfl fun c' _ => heq c', sum_const, card_univ, smul_eq_mul, mul_comm]

theorem mem_firstCells_addrH (n : FirstNonce P) (i : P.Row) (a : ZMod 2) (t : P.Key)
    (e : P.Pad) :
    (⟨.addrH, (i, a, t, e)⟩ : P.Addr) ∈ firstCells n ↔ t = (n i).1 ∧ e = (n i).2.1 a := by
  unfold firstCells
  rw [mem_filter]
  simp [firstCell]

theorem mem_firstCells_addrF (n : FirstNonce P) (i : P.Row) (a : ZMod 2) (z : P.Pad) :
    (⟨.addrF, (i, a, z)⟩ : P.Addr) ∈ firstCells n ↔ z = (n i).2.2 a := by
  unfold firstCells
  rw [mem_filter]
  simp [firstCell]

end Cover

end FirstFlight

open FirstFlight in
/-- **(A8)** Every address lies in at most `firstCover P = |N| / |Pad|` of the sets
`firstCells n`. -/
theorem firstCover (P : Params) : FirstCellsCover P := by
  intro x
  rcases x with ⟨d, x⟩
  cases d with
  | addrH =>
    rcases x with ⟨i, a, t, e⟩
    refine le_trans (card_le_card (subset_iff.mpr fun n hn => ?_))
      (card_fiber_le (projD P i a) (projD_surjective P i a) e)
    have h := (Finset.mem_filter.mp hn).2
    rw [mem_firstCells_addrH] at h
    exact Finset.mem_filter.mpr ⟨mem_univ _, h.2.symm⟩
  | addrF =>
    rcases x with ⟨i, a, z⟩
    refine le_trans (card_le_card (subset_iff.mpr fun n hn => ?_))
      (card_fiber_le (projZ P i a) (projZ_surjective P i a) z)
    have h := (Finset.mem_filter.mp hn).2
    rw [mem_firstCells_addrF] at h
    exact Finset.mem_filter.mpr ⟨mem_univ _, h.symm⟩
  | _ =>
    refine (card_eq_zero.mpr (filter_eq_empty_iff.mpr fun n _ h => ?_)).trans_le (Nat.zero_le _)
    simp only [firstCells, mem_filter, mem_univ, true_and] at h
    exact Bool.false_ne_true h


namespace FirstFlight

/-! ### Step 1: the time-zero prescription is a change of variables -/

section Step1

variable {P : Params}

theorem zmod2_eq_or (a b : ZMod 2) : a = b ∨ a = b + 1 := by
  revert a b; decide

theorem zmod2_add_one_ne (b : ZMod 2) : b + 1 ≠ b := by
  revert b; decide

theorem zmod2_add_one_add_one (b : ZMod 2) : b + 1 + 1 = b := by
  revert b; decide

variable (P) in
/-- Values of the four flight-1 cells of every row: `H_{i,a}` and `F_{i,a}`. -/
abbrev CellVals := P.Row → (ZMod 2 → P.Pad) × (ZMod 2 → P.Key)

/-- Write `R` into the four cells of every row selected by the nonce `n`. -/
def writeCells (T : P.Table) (n : FirstNonce P) (R : CellVals P) : P.Table
  | ⟨.addrH, (i, a, t, d)⟩ =>
    if t = (n i).1 ∧ d = (n i).2.1 a then (R i).1 a else T ⟨.addrH, (i, a, t, d)⟩
  | ⟨.addrF, (i, a, z)⟩ => if z = (n i).2.2 a then (R i).2 a else T ⟨.addrF, (i, a, z)⟩
  | x => T x

/-- Read the four cells of every row selected by the nonce `n`. -/
def readCells (T : P.Table) (n : FirstNonce P) : CellVals P := fun i =>
  (fun a => T.addrH i a (n i).1 ((n i).2.1 a), fun a => T.addrF i a ((n i).2.2 a))

/-- The values `programFirst` writes. -/
def progVals (n : FirstNonce P) (keys : P.Row → ZMod 2 → P.Key) : CellVals P := fun i =>
  (fun a => (n i).2.2 a + (n i).2.1 (a + 1), fun a => keys i a - (n i).1)

theorem programFirst_eq_writeCells (T : P.Table) (n : FirstNonce P)
    (keys : P.Row → ZMod 2 → P.Key) :
    programFirst T (firstFlight n) (firstPads n) keys = writeCells T n (progVals n keys) := by
  funext x
  rcases x with ⟨d, x⟩
  cases d with
  | addrH => rcases x with ⟨i, a, t, e⟩; rfl
  | addrF => rcases x with ⟨i, a, z⟩; rfl
  | _ => rfl

theorem writeCells_writeCells (T : P.Table) (n : FirstNonce P) (R R' : CellVals P) :
    writeCells (writeCells T n R) n R' = writeCells T n R' := by
  funext x
  rcases x with ⟨d, x⟩
  cases d with
  | addrH =>
    rcases x with ⟨i, a, t, e⟩
    by_cases h : t = (n i).1 ∧ e = (n i).2.1 a <;> simp [writeCells, h]
  | addrF =>
    rcases x with ⟨i, a, z⟩
    by_cases h : z = (n i).2.2 a <;> simp [writeCells, h]
  | _ => rfl

theorem writeCells_readCells (T : P.Table) (n : FirstNonce P) :
    writeCells T n (readCells T n) = T := by
  funext x
  rcases x with ⟨d, x⟩
  cases d with
  | addrH =>
    rcases x with ⟨i, a, t, e⟩
    by_cases h : t = (n i).1 ∧ e = (n i).2.1 a
    · obtain ⟨rfl, rfl⟩ := h
      simp [writeCells, readCells, Params.Table.addrH]
    · simp [writeCells, h]
  | addrF =>
    rcases x with ⟨i, a, z⟩
    by_cases h : z = (n i).2.2 a
    · subst h
      simp [writeCells, readCells, Params.Table.addrF]
    · simp [writeCells, h]
  | _ => rfl

theorem addrH_writeCells (T : P.Table) (n : FirstNonce P) (R : CellVals P) (i : P.Row)
    (a : ZMod 2) : (writeCells T n R).addrH i a (n i).1 ((n i).2.1 a) = (R i).1 a := by
  simp [writeCells, Params.Table.addrH]

theorem addrF_writeCells (T : P.Table) (n : FirstNonce P) (R : CellVals P) (i : P.Row)
    (a : ZMod 2) : (writeCells T n R).addrF i a ((n i).2.2 a) = (R i).2 a := by
  simp [writeCells, Params.Table.addrF]

theorem setup_writeCells (T : P.Table) (n : FirstNonce P) (R : CellVals P) (i : P.Row) :
    (writeCells T n R).setup i = T.setup i := rfl

theorem readCells_writeCells (T : P.Table) (n : FirstNonce P) (R : CellVals P) :
    readCells (writeCells T n R) n = R := by
  funext i
  ext a
  · exact addrH_writeCells T n R i a
  · exact addrF_writeCells T n R i a

variable (b : P.Row → ZMod 2) (kc : P.Row → P.KeyCoins)

/-- The keys of `game1`: the honest key on branch `bᵢ`, `Kᵢ` on the other. -/
def keysOf (T : P.Table) (K : P.Row → P.Key) : P.Row → ZMod 2 → P.Key := fun i a =>
  if a = b i then P.pubKey (T.setup i) (kc i) else K i

/-- The real receiver's flight 1 on table `T` with pads `z, d`, completed to a nonce by the
pads `z_{i,1-bᵢ} = d_{i,bᵢ} + H_{i,1-bᵢ}(tᵢ, d_{i,1-bᵢ})` that the sender's opening computes. -/
def recvNonce (T : P.Table) (z d : P.Row → P.Pad) : FirstNonce P := fun i =>
  let m := P.hideKey (fun a z => T.addrF i a z) (fun a t d => T.addrH i a t d) (b i)
    (P.pubKey (T.setup i) (kc i)) (z i) (d i)
  (m.1, m.2, fun a => if a = b i then z i else d i + T.addrH i a m.1 (m.2 a))

theorem flight1_eq_recvNonce (T : P.Table) (z d : P.Row → P.Pad) (ρ : P.Seed) (ab : P.OutSeed) :
    Receiver.flight1 T ⟨b, kc, z, d, ρ, ab⟩ = firstFlight (recvNonce b kc T z d) := rfl

theorem recvNonce_fst (T : P.Table) (z d : P.Row → P.Pad) (i : P.Row) :
    (recvNonce b kc T z d i).1 = P.pubKey (T.setup i) (kc i) - T.addrF i (b i) (z i) := rfl

theorem recvNonce_d (T : P.Table) (z d : P.Row → P.Pad) (i : P.Row) (a : ZMod 2) :
    (recvNonce b kc T z d i).2.1 a =
      if a = b i then d i else z i + T.addrH i (b i) (recvNonce b kc T z d i).1 (d i) := rfl

theorem recvNonce_z (T : P.Table) (z d : P.Row → P.Pad) (i : P.Row) (a : ZMod 2) :
    (recvNonce b kc T z d i).2.2 a =
      if a = b i then z i
      else d i + T.addrH i a (recvNonce b kc T z d i).1 ((recvNonce b kc T z d i).2.1 a) := rfl

/-- On the prescribed table, the receiver's flight 1 with the selected pads of `n` is `n`. -/
theorem recvNonce_program (hpad : ∀ x : P.Pad, x + x = 0) (T : P.Table) (n : FirstNonce P)
    (K : P.Row → P.Key) :
    recvNonce b kc (writeCells T n (progVals n (keysOf b kc T K))) (fun i => (n i).2.2 (b i))
      (fun i => (n i).2.1 (b i)) = n := by
  funext i
  have h1 : (recvNonce b kc (writeCells T n (progVals n (keysOf b kc T K)))
      (fun i => (n i).2.2 (b i)) (fun i => (n i).2.1 (b i)) i).1 = (n i).1 := by
    simp only [recvNonce_fst, addrF_writeCells, progVals, keysOf, ↓reduceIte, setup_writeCells,
      sub_sub_cancel]
  have h2 : (recvNonce b kc (writeCells T n (progVals n (keysOf b kc T K)))
      (fun i => (n i).2.2 (b i)) (fun i => (n i).2.1 (b i)) i).2.1 = (n i).2.1 := by
    funext a
    rw [recvNonce_d, h1]
    simp only [addrH_writeCells, progVals]
    rcases zmod2_eq_or a (b i) with rfl | rfl
    · simp
    · simp only [zmod2_add_one_ne, ↓reduceIte]
      rw [← add_assoc, hpad, zero_add]
  have h3 : (recvNonce b kc (writeCells T n (progVals n (keysOf b kc T K)))
      (fun i => (n i).2.2 (b i)) (fun i => (n i).2.1 (b i)) i).2.2 = (n i).2.2 := by
    funext a
    rw [recvNonce_z, h1, h2]
    rcases zmod2_eq_or a (b i) with rfl | rfl
    · simp
    · simp only [zmod2_add_one_ne, ↓reduceIte, addrH_writeCells, progVals, zmod2_add_one_add_one]
      rw [add_comm ((n i).2.2 _), ← add_assoc, hpad, zero_add]
  exact Prod.ext h1 (Prod.ext h2 h3)

theorem keyOf_program (T : P.Table) (n : FirstNonce P) (K : P.Row → P.Key) (i : P.Row) :
    (writeCells T n (progVals n (keysOf b kc T K))).addrF i (b i + 1) ((n i).2.2 (b i + 1)) +
      (n i).1 = K i := by
  simp only [addrF_writeCells, progVals, keysOf, zmod2_add_one_ne, ↓reduceIte, sub_add_cancel]

/-- On any table, writing back what `programFirst` would write at the receiver's nonce changes
nothing. -/
theorem progVals_recvNonce (hpad : ∀ x : P.Pad, x + x = 0) (T : P.Table)
    (z d : P.Row → P.Pad) :
    progVals (recvNonce b kc T z d) (keysOf b kc T fun i =>
        T.addrF i (b i + 1) ((recvNonce b kc T z d i).2.2 (b i + 1)) +
          (recvNonce b kc T z d i).1) =
      readCells T (recvNonce b kc T z d) := by
  funext i
  ext a
  · simp only [progVals, readCells]
    rcases zmod2_eq_or a (b i) with rfl | rfl
    · rw [recvNonce_z b kc T z d i (b i), recvNonce_d b kc T z d i (b i + 1),
        recvNonce_d b kc T z d i (b i)]
      simp only [zmod2_add_one_ne, ↓reduceIte]
      rw [← add_assoc, hpad, zero_add]
    · rw [zmod2_add_one_add_one, recvNonce_z b kc T z d i (b i + 1),
        recvNonce_d b kc T z d i (b i)]
      simp only [zmod2_add_one_ne, ↓reduceIte]
      rw [add_right_comm, hpad, zero_add]
  · simp only [progVals, readCells, keysOf]
    rcases zmod2_eq_or a (b i) with rfl | rfl
    · rw [recvNonce_z b kc T z d i (b i), recvNonce_fst b kc T z d i]
      simp only [↓reduceIte, sub_sub_cancel]
    · simp only [zmod2_add_one_ne, ↓reduceIte, add_sub_cancel_right]

/-- The change of variables of step 1. -/
def cellEquiv (hpad : ∀ x : P.Pad, x + x = 0) :
    P.Table × FirstNonce P × (P.Row → P.Key) ≃
      P.Table × (P.Row → P.Pad) × (P.Row → P.Pad) × CellVals P where
  toFun x := (writeCells x.1 x.2.1 (progVals x.2.1 (keysOf b kc x.1 x.2.2)),
    fun i => (x.2.1 i).2.2 (b i), fun i => (x.2.1 i).2.1 (b i), readCells x.1 x.2.1)
  invFun y :=
    (writeCells y.1 (recvNonce b kc y.1 y.2.1 y.2.2.1) y.2.2.2,
      recvNonce b kc y.1 y.2.1 y.2.2.1, fun i =>
        y.1.addrF i (b i + 1) ((recvNonce b kc y.1 y.2.1 y.2.2.1 i).2.2 (b i + 1)) +
          (recvNonce b kc y.1 y.2.1 y.2.2.1 i).1)
  left_inv := by
    rintro ⟨T, n, K⟩
    dsimp only
    rw [recvNonce_program b kc hpad, writeCells_writeCells, writeCells_readCells]
    exact Prod.ext rfl (Prod.ext rfl (funext fun i => keyOf_program b kc T n K i))
  right_inv := by
    rintro ⟨T, z, d, R⟩
    dsimp only
    have hk : ∀ K, keysOf b kc (writeCells T (recvNonce b kc T z d) R) K = keysOf b kc T K :=
      fun _ => rfl
    rw [writeCells_writeCells, readCells_writeCells, hk, progVals_recvNonce b kc hpad,
      writeCells_readCells]
    refine Prod.ext rfl (Prod.ext ?_ (Prod.ext ?_ rfl))
    · funext i
      simp [recvNonce_z]
    · funext i
      simp [recvNonce_d]

end Step1

end FirstFlight

end EchoOT.BatchOT.CorruptSender.Proofs
