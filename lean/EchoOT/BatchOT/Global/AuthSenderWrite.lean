import EchoOT.BatchOT.Global.AuthenticatedForward

/-! The corrupt-sender simulator uses the native authenticated oracle and submits
the entire first-flight write to the private command of wrapped ideal OT. -/
noncomputable section
namespace EchoOT.BatchOT.Global.AuthSender

open Cslib Cslib.Quantum Cslib.Crypto.Protocols.UC Cslib.Crypto.Protocols.UC.Quantum
open Cslib.Crypto.Protocols.UC.GlobalPort (Inside)
open Cslib.Crypto.Protocols.UC.ProgrammableRO (Writes Position)
open EchoOT.BatchOT EchoOT.BatchOTq Compact AuthenticatedLayout
open EchoOT.BatchOT.CorruptSender (SimConfig)
open ReceiverRuntime (W Reg)

variable {P : Params} {Sid : Type} [Session Sid]

/-- Visit the two branches in row-code order, independently of the runtime
representation of finite sets. -/
private def branches (P : Params) : List (P.Row × ZMod 2) :=
  let rows := (List.finRange (Fintype.card P.Row)).map P.rowEnum.symm
  rows.map (fun i => (i, 0)) ++ rows.map (fun i => (i, 1))

private theorem mem_branches (P : Params) (x : P.Row × ZMod 2) :
    x ∈ branches P := by
  obtain ⟨i,a⟩ := x
  have hi : i ∈ (List.finRange (Fintype.card P.Row)).map P.rowEnum.symm :=
    List.mem_map.mpr ⟨P.rowEnum i, List.mem_finRange _, P.rowEnum.symm_apply_apply i⟩
  have ha : a = 0 ∨ a = 1 := by revert a; decide
  unfold branches
  apply List.mem_append.mpr
  rcases ha with rfl | rfl
  · exact .inl (List.mem_map.mpr ⟨i, hi, rfl⟩)
  · exact .inr (List.mem_map.mpr ⟨i, hi, rfl⟩)

private def addresses (f : P.Flight1) (z : P.Row → ZMod 2 → P.Pad) : List P.Addr :=
  let branches := branches P
  branches.map (fun (i, a) => ⟨.addrH, (i, a, (f i).1, (f i).2 a)⟩) ++
    branches.map (fun (i, a) => ⟨.addrF, (i, a, z i a)⟩)

private theorem mem_addresses (f : P.Flight1) (z : P.Row → ZMod 2 → P.Pad)
    (x : P.Addr) : x ∈ addresses f z ↔ x ∈ Programmable.senderAddresses f z := by
  simp only [addresses, Programmable.senderAddresses, List.mem_append, List.mem_map,
    Finset.mem_union, Finset.mem_image, mem_branches, Finset.mem_univ]
  rfl

private theorem addresses_length (f : P.Flight1) (z : P.Row → ZMod 2 → P.Pad) :
    (addresses f z).length = 4 * Fintype.card P.Row := by
  simp [addresses, branches]
  omega

/-- The finite batch listing the first-flight patch. -/
def write (f : P.Flight1) (z : P.Row → ZMod 2 → P.Pad)
    (K : P.Row → ZMod 2 → P.Key) : Writes (Value (P := P)) :=
  (addresses f z).filterMap fun x =>
    (firstWrite f z K x).map fun v => ⟨(⟨.main, x⟩ : Key P), v⟩

private theorem filterMap_length {α β : Type} (xs : List α) (f : α → Option β)
    (hit : ∀ x ∈ xs, (f x).isSome) : (xs.filterMap f).length = xs.length := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    have hx := hit x (by simp)
    have ht := ih (fun y hy => hit y (by simp [hy]))
    cases h : f x with
    | none => simp [h] at hx
    | some y => simp [h, ht]

theorem write_length (f : P.Flight1) (z : P.Row → ZMod 2 → P.Pad)
    (K : P.Row → ZMod 2 → P.Key) : (write f z K).length = 4 * Fintype.card P.Row := by
  unfold write
  rw [filterMap_length, addresses_length]
  intro x hx
  simp only [addresses, List.mem_append, List.mem_map] at hx
  rcases hx with ⟨⟨i,a⟩,_,rfl⟩ | ⟨⟨i,a⟩,_,rfl⟩ <;> simp [firstWrite]

theorem write_length_le (f : P.Flight1) (z : P.Row → ZMod 2 → P.Pad)
    (K : P.Row → ZMod 2 → P.Key) : (write f z K).length ≤ 4 * Fintype.card P.Row :=
  (write_length f z K).le

private def assignments (p : (x : P.Addr) → Option (P.Val x)) (xs : List P.Addr) :
    Writes (Value (P := P)) :=
  xs.filterMap fun x => (p x).map fun v => ⟨(⟨.main, x⟩ : Key P), v⟩

private theorem assignments_main (p : (x : P.Addr) → Option (P.Val x))
    (xs : List P.Addr) (x : P.Addr) :
    (assignments p xs).dlookup (⟨.main, x⟩ : Key P) =
      if x ∈ xs then p x else none := by
  induction xs with
  | nil => simp [assignments]
  | cons y ys ih =>
    rw [assignments] at ih
    rw [assignments, List.filterMap_cons]
    by_cases h : x = y
    · subst y
      cases hp : p x <;> simp only [hp, Option.map_none, Option.map_some, ih,
        List.dlookup_cons_eq, List.mem_cons, true_or, ite_true, ite_self]
    · have hk : (⟨.main, x⟩ : Key P) ≠ ⟨.main, y⟩ :=
        fun e => h (Sigma.mk.inj_iff.mp e).2.eq
      cases hp : p y <;> simp [ih, h, List.dlookup_cons_ne, hk]

private theorem assignments_other (p : (x : P.Addr) → Option (P.Val x))
    (xs : List P.Addr) (x : Key P) (h : x.1 ≠ .main) :
    (assignments p xs).dlookup x = none := by
  induction xs with
  | nil => rfl
  | cons y ys ih =>
    rw [assignments, List.filterMap_cons]
    have hk : x ≠ ⟨.main, y⟩ := fun e => h (congrArg Sigma.fst e)
    cases hp : p y <;>
      simpa [hp, assignments, List.dlookup_cons_ne, hk, Ne.symm hk] using ih

theorem write_main (f : P.Flight1) (z : P.Row → ZMod 2 → P.Pad)
    (K : P.Row → ZMod 2 → P.Key) (x : P.Addr) :
    (write f z K).dlookup (⟨.main, x⟩ : Key P) = firstWrite f z K x := by
  change (assignments (firstWrite f z K) _).dlookup _ = _
  rw [assignments_main]
  split
  · rfl
  · rename_i hm
    cases hp : firstWrite f z K x
    · rfl
    · exact False.elim (hm ((mem_addresses f z x).mpr
        (Programmable.senderAddresses_complete f z K x (by simp [hp]))))

theorem write_other (f : P.Flight1) (z : P.Row → ZMod 2 → P.Pad)
    (K : P.Row → ZMod 2 → P.Key) (x : Key P) (h : x.1 ≠ .main) :
    (write f z K).dlookup x = none :=
  assignments_other _ _ x h

def batch : Programmable.Batch P → Writes (Value (P := P))
  | .sender f z K => write f z K
  | .receiver x h => AuthenticatedForward.write (x, h)

variable [DecidableEq Sid]

omit [Session Sid] in
/-- An accepted native batch has the same effective table as the guarded
installation. Other sessions keep their current tables, including earlier writes. -/
theorem program_agrees (s : Sid) (f : P.Flight1) (z : P.Row → ZMod 2 → P.Pad)
    (K : P.Row → ZMod 2 → P.Key) (old : Programmable.State P Sid)
    (g : Quantum.ProgrammableRO.State Sid (Value (P := P)))
    (table : g.lookup = readTables old.tables)
    (fresh : old.registered s = none) (unused : old.spent s = false) :
    let guarded := Programmable.installFresh old s (.sender f z K)
    let native := g.program (.component (⟨s, none⟩ : Position Sid 2)) (write f z K)
    guarded.1 = native.1 ∧ native.2.lookup = readTables guarded.2.tables := by
  dsimp only
  let req := Programmable.Batch.sender f z K
  let mid := (Programmable.register old s .sender).2
  have hreg : mid.registered s = some req.role := by
    simp [mid, req, Programmable.register, Programmable.Batch.role, fresh]
  have hspent : mid.spent s = false := by
    simp [mid, Programmable.register, fresh, unused]
  rw [Programmable.installFresh_success old s req fresh unused]
  change true = _ ∧ _ = readTables (Programmable.program mid s req).2.tables
  rw [Programmable.program_at mid s req hreg hspent]
  constructor
  · rfl
  · change _ = readTables (Function.update mid.tables s (req.apply (mid.tables s)))
    rw [Programmable.register_tables old s .sender]
    funext ⟨j, x⟩
    rw [Quantum.ProgrammableRO.State.lookup_program, table]
    by_cases hj : j = s
    · subst j
      rw [ite_eq_left rfl]
      rcases x with ⟨h, x⟩
      cases h
      · simp [write_main, readTables, req, Programmable.Batch.apply]
      · simp [write_other f z K ⟨.bind, x⟩ (by intro e; cases e), readTables, req, Programmable.Batch.apply]
      · simp [write_other f z K ⟨.first, x⟩ (by intro e; cases e), readTables, req, Programmable.Batch.apply]
      · simp [write_other f z K ⟨.challenge, x⟩ (by intro e; cases e), readTables, req, Programmable.Batch.apply]
    · rw [ite_eq_right hj]
      rcases x with ⟨h, x⟩
      cases h <;> simp [readTables, Function.update_of_ne hj]


end EchoOT.BatchOT.Global.AuthSender
