module

public import EchoOT.LocalUC
public import EchoOT.ProofInterface
public import CslibFrontier.Probability.PMF.Uniform
import all EchoOT.LocalUC

/-!
# MR19 and proof domains on the native oracle port

The address layout gives each wire address a domain. MR19 answers are keys, proof
answers use the proof system's range, and padding addresses have a fixed zero response.
Restricting the native uniform table to the two domains gives independent uniform tables.
-/

public section

namespace EchoOT.ProofDomains

open LocalUC (Bits Oracle)
open Cslib.Probability.PMF

abbrev Label (K A Pad : Type) := K ⊕ (A ⊕ Pad)

abbrev Answer {K A Pad : Type} (V : Type) : Label K A Pad → Type
  | .inl _ => K
  | .inr (.inl _) => V
  | .inr (.inr _) => Unit

abbrev answerFintype {K A V Pad : Type} [Fintype K] [Fintype V] (a : Label K A Pad) :
    Fintype (Answer V a) :=
  match a with
  | .inl _ => inferInstanceAs (Fintype K)
  | .inr (.inl _) => inferInstanceAs (Fintype V)
  | .inr (.inr _) => inferInstanceAs (Fintype Unit)

theorem answerNonempty {K A V Pad : Type} [Nonempty K] [Nonempty V] (a : Label K A Pad) :
    Nonempty (Answer V a) :=
  match a with
  | .inl _ => inferInstanceAs (Nonempty K)
  | .inr (.inl _) => inferInstanceAs (Nonempty V)
  | .inr (.inr _) => inferInstanceAs (Nonempty Unit)

structure Layout (K A V Pad : Type) where
  addressWidth : Nat
  answerWidth : Nat
  label : Bits addressWidth ≃ Label K A Pad
  encodeMR : K ↪ Bits answerWidth
  encodeProof : V ↪ Bits answerWidth

namespace Layout

variable {K A V Pad : Type} (L : Layout K A V Pad)

@[expose] def encodeLabel : (a : Label K A Pad) → Answer V a ↪ Bits L.answerWidth
  | .inl _ => L.encodeMR
  | .inr (.inl _) => L.encodeProof
  | .inr (.inr _) => ⟨fun _ _ => false, fun u v _ => Subsingleton.elim (α := Unit) u v⟩

end Layout

abbrev Family (K A V Pad : Nat → Type) := ∀ n, Layout (K n) (A n) (V n) (Pad n)

namespace Family

variable {K A V Pad : Nat → Type} (L : Family K A V Pad)
variable [∀ n, Fintype (K n)] [∀ n, Nonempty (K n)]
  [∀ n, Fintype (V n)] [∀ n, Nonempty (V n)]

abbrev oracle : Oracle where
  addressWidth := fun n => (L n).addressWidth
  answerWidth := fun n => (L n).answerWidth
  Value := fun n a => Answer (V n) ((L n).label a)
  finite := fun n a => answerFintype ((L n).label a)
  nonempty := fun n a => answerNonempty ((L n).label a)
  encode := fun n a => (L n).encodeLabel ((L n).label a)

@[expose] def mrAddress (n : Nat) (k : K n) : (L.oracle).Address n :=
  (L n).label.symm (.inl k)

@[expose] def proofAddress (n : Nat) (a : A n) : (L.oracle).Address n :=
  (L n).label.symm (.inr (.inl a))

@[expose] def mrAnswer (n : Nat) (k : K n) : (L.oracle).Value n (L.mrAddress n k) ≃ K n :=
  Equiv.cast (congrArg (Answer (V n)) ((L n).label.apply_symm_apply (.inl k)))

@[expose] def proofAnswer (n : Nat) (a : A n) : (L.oracle).Value n (L.proofAddress n a) ≃ V n :=
  Equiv.cast (congrArg (Answer (V n)) ((L n).label.apply_symm_apply (.inr (.inl a))))

/-- Relabel the dependent table by domains and discard the uniquely determined padding. -/
@[expose] def tables (n : Nat) : (L.oracle).Table n ≃ (K n → K n) × (A n → V n) :=
  (Equiv.piCongrLeft (Answer (V n)) (L n).label).trans <|
    (Equiv.sumPiEquivProdPi (Answer (V n))).trans <|
      (Equiv.refl (K n → K n)).prodCongr <|
        (Equiv.sumPiEquivProdPi (fun a => Answer (V n) (.inr (α := K n) a))).trans
          (Equiv.prodUnique (A n → V n) (Pad n → Unit))

theorem mr_table_apply (n : Nat) (H : (L.oracle).Table n) (k : K n) :
    (L.tables n H).1 k = L.mrAnswer n k (H (L.mrAddress n k)) := by
  change Equiv.piCongrLeft (Answer (V n)) (L n).label H (.inl k) = _
  rw [Equiv.piCongrLeft_apply_eq_cast]
  rfl

theorem proof_table_apply (n : Nat) (H : (L.oracle).Table n) (a : A n) :
    (L.tables n H).2 a = L.proofAnswer n a (H (L.proofAddress n a)) := by
  change Equiv.piCongrLeft (Answer (V n)) (L n).label H (.inr (.inl a)) = _
  rw [Equiv.piCongrLeft_apply_eq_cast]
  rfl

/-- Sampling the full native table gives the same law as independently drawing the two
raw tables. The equality covers every joint outcome of the two restrictions. -/
theorem sample_tables (n : Nat) [DecidableEq (K n)] [Fintype (A n)] [DecidableEq (A n)] :
    ((L.oracle).sample n).map (L.tables n) =
      (uniformOfFintype (K n → K n)).bind (fun h => (uniformOfFintype (A n → V n)).map (h, ·)) := by
  let _ : ∀ a : (L.oracle).Address n, Fintype ((L.oracle).Value n a) := (L.oracle).finite n
  let _ : ∀ a : (L.oracle).Address n, Nonempty ((L.oracle).Value n a) := (L.oracle).nonempty n
  unfold Oracle.sample
  rw [uniformOfFintype_map_equiv, uniformOfFintype_prod]

theorem proof_write_preserves_mr (n : Nat) (H : (L.oracle).Table n) (a : A n)
    (v : (L.oracle).Value n (L.proofAddress n a)) :
    (L.tables n ((L.oracle).write n H (L.proofAddress n a) v)).1 = (L.tables n H).1 := by
  funext k
  have distinct : L.mrAddress n k ≠ L.proofAddress n a := by
    intro equal
    have same : (.inl k : Label (K n) (A n) (Pad n)) = .inr (.inl a) :=
      (L n).label.symm.injective equal
    cases same
  simp only [mr_table_apply, Oracle.write_other _ _ _ _ _ distinct]

theorem mr_write_preserves_proof (n : Nat) (H : (L.oracle).Table n) (k : K n)
    (v : (L.oracle).Value n (L.mrAddress n k)) :
    (L.tables n ((L.oracle).write n H (L.mrAddress n k) v)).2 = (L.tables n H).2 := by
  funext a
  have distinct : L.proofAddress n a ≠ L.mrAddress n k := by
    intro equal
    have same : (.inr (.inl a) : Label (K n) (A n) (Pad n)) = .inl k :=
      (L n).label.symm.injective equal
    cases same
  simp only [proof_table_apply, Oracle.write_other _ _ _ _ _ distinct]

/-- The native honest program performs the proof program's reads at their tagged addresses. -/
@[expose] def readProgram (n : Nat) {X : Type} :
    ProofInterface.Action (A n) (V n) false X → LocalUC.Reads L.oracle n X
  | .done x => .done x
  | .read a next => .lookup (L.proofAddress n a) fun v => readProgram n (next (L.proofAnswer n a v))
  | .program permit _ _ _ => nomatch permit

@[simp] theorem readProgram_run (n : Nat) [DecidableEq (A n)] (H : (L.oracle).Table n) {X : Type}
    (p : ProofInterface.Action (A n) (V n) false X) :
    (L.readProgram n p).run H = (p.run (L.tables n H).2).1 := by
  induction p with
  | done => rfl
  | read a next ih =>
    change (L.readProgram n (next (L.proofAnswer n a (H (L.proofAddress n a))))).run H =
      ((next ((L.tables n H).2 a)).run (L.tables n H).2).1
    rw [← L.proof_table_apply]
    exact ih _
  | program permit => cases permit

/-- Install the proof game's prover and verifier in the native routines, preserving every
proof input and the sender's proof tape. The ordinary MR19 reads use the other domain. -/
@[expose] def routines (n : Nat) (P : Real.Primitives (K n)) {SimTape : Type}
    (S : ProofInterface.Scheme (A n) (V n) (ProofInterface.Statement P) (ProofInterface.Witness P)
      P.Proof P.ProofCoins SimTape) : LocalUC.OracleRoutines L.oracle n P where
  address := L.mrAddress n
  decodeKey := fun k v => L.mrAnswer n k v
  prove := fun t p c r Y ρ => L.readProgram n (S.prove (t, p, c) (r, Y) ρ)
  verify := fun t p c π => L.readProgram n (S.verify (t, p, c) π)

theorem routines_bind (n : Nat) [DecidableEq (A n)] (P : Real.Primitives (K n)) {SimTape : Type}
    (S : ProofInterface.Scheme (A n) (V n) (ProofInterface.Statement P) (ProofInterface.Witness P)
      P.Proof P.ProofCoins SimTape) (H : (L.oracle).Table n) :
    (L.routines n P S).bind H = ProofInterface.withTables P S (L.tables n H) := by
  have hash : (fun k => L.mrAnswer n k (H (L.mrAddress n k))) = (L.tables n H).1 :=
    funext fun k => (L.mr_table_apply n H k).symm
  simp only [LocalUC.OracleRoutines.bind, routines, ProofInterface.withTables,
    ProofInterface.withProof, readProgram_run, hash]

end Family

end EchoOT.ProofDomains
