import QromOT.Efficiency.Sampling.Lookup
import QromOT.Efficiency.Execution.TestLedger
import QromOT.Efficiency.Reduction.HonestDense

/-! # Honest-test coefficient words

The four target hash families use different private read counts. Encode each
descriptor at its actual degree, preserving the independent tape law.
-/

noncomputable section
namespace QromOT.BatchOT.Global.CertifiedFixed
open Cslib Cslib.Crypto.Protocols.UC Turing.MultiTapeTM
open AuthenticatedLayout SessionRouting CertifiedHash QromOT.BatchOT.FS.Domains

variable {P : Params} {Sid : Type} {s : ℕ} (code : Sid ↪ BitString s) (C : Codecs P)
  {c : Dom4 → ℕ} {Q : ℕ}

def mixedDescriptor (t : MixedCoefficients code C c Q) (d : queryDomain) : QueryData :=
  have hw : domainWidth code C d ≠ 0 := by
    rcases d with ⟨_ | _, i⟩ <;> simp [domainWidth,Coordinates.fieldWidth]
  addressQuery hw (domainAddressWidth code C d) (C d.2).replyWidth (t d)

def mixedBank (t : MixedCoefficients code C c Q) :=
  List.ofFn fun i : Fin 22 => mixedDescriptor code C t (domainIndex.symm i)

theorem mixedBank_get (t : MixedCoefficients code C c Q) (d : queryDomain) :
    (mixedBank code C t).getD (domainIndex d) ((0,0),([],[])) = mixedDescriptor code C t d := by
  rw [mixedBank,List.getD_ofFn,Equiv.symm_apply_apply]

theorem mixedBank_fits (t : MixedCoefficients code C c Q) {A W B K : ℕ}
    (ha : ∀ d, domainAddressWidth code C d ≤ A) (hw : ∀ d, domainWidth code C d ≤ W)
    (hb : ∀ i, (C i).replyWidth ≤ B) (hk : ∀ d, mixedDegree c Q d ≤ K) :
    (encList queryEncoding (mixedBank code C t)).length ≤ bankBound A W B K := by
  unfold bankBound
  rw [show 22 = (mixedBank code C t).length by simp [mixedBank]]
  apply length_encList_le
  intro q hq
  rw [mixedBank,List.mem_ofFn] at hq
  obtain ⟨i,rfl⟩ := hq
  unfold mixedDescriptor
  rw [addressQuery_encoding_length]
  have h := Nat.mul_le_mul (hk (domainIndex.symm i)) (show 2 * domainWidth code C (domainIndex.symm i) + 1 ≤ 2 * W + 1 by
    have := hw (domainIndex.symm i); omega)
  have := ha (domainIndex.symm i)
  have := hw (domainIndex.symm i)
  have := hb (domainIndex.symm i).2
  omega

def mixedTable [DecidableEq Sid] (sid : Sid) (t : MixedCoefficients code C c Q) :
    ForeignSeed.Bank P Sid :=
  ForeignSeed.reshape fun i =>
    if i.2.1 = sid then (C i.1).hash.hash (fun _ => t (false,i.1)) i.2.2
    else ((C i.1).withSession code).hash.hash (fun _ => t (true,i.1)) i.2

private theorem target_entry (t : MixedCoefficients code C c Q)
    (i : ForeignSeed.Kind) (x : ForeignSeed.Arg P i) :
    (C i).reply.toFun (fun j => (queryEval
      (mixedDescriptor code C t (false,i),List.ofFn ((C i).address x))).getD j.val false) =
    (C i).hash.hash (fun _ => t (false,i)) x := by
  unfold mixedDescriptor Coordinates.hash
  exact addressQuery_hash _ _ _ _ _ _ _

private theorem foreign_entry (t : MixedCoefficients code C c Q)
    (i : ForeignSeed.Kind) (x : Sid × ForeignSeed.Arg P i) :
    (C i).reply.toFun (fun j => (queryEval
      (mixedDescriptor code C t (true,i),List.ofFn (((C i).withSession code).address x))).getD j.val false) =
    ((C i).withSession code).hash.hash (fun _ => t (true,i)) x := by
  unfold mixedDescriptor Coordinates.hash
  exact addressQuery_hash _ _ _ _ _ _ _

theorem mixed_foreign [DecidableEq Sid] (sid : Sid) (t : MixedCoefficients code C c Q)
    (q : Sid × Key P) (h : q.1 ≠ sid) :
    mixedTable code C sid t q =
      ForeignSeed.table (foreign code C) (mixedSeedEquiv code C c Q t).2 q := by
  unfold mixedTable ForeignSeed.table
  apply ForeignSeed.reshape_local
  have hi : (ForeignSeed.cell q).2.1 = q.1 := by
    rcases q with ⟨v, ⟨port,x⟩⟩
    cases port <;> rfl
  rw [hi,ite_eq_right h]
  rfl

theorem mixed_target [Nonempty P.Table] [Nonempty P.Seed] [DecidableEq Sid] (sid : Sid) (t : MixedCoefficients code C c Q)
    (x : Key P) :
    mixedTable code C sid t (sid,x) = readTables
      (fun _ : Sid => honestFixedTables (target C) c (mixedSeedEquiv code C c Q t).1)
      (sid,x) := by
  rcases x with ⟨port,x⟩
  cases port with
  | main =>
    rcases x with ⟨d,x⟩
    simp [mixedTable,ForeignSeed.reshape,readTables]
    rfl
  | _ =>
    simp [mixedTable,ForeignSeed.reshape,readTables]
    rfl

section Lookup
variable {X : Type} {F : X → Params} {S : X → Type} [∀ p, Session (S p)] [∀ p, DecidableEq (S p)]
  {b : X → ℕ} (codes : ∀ p, S p ↪ BitString (b p))
  (coords : ∀ p, Codecs (F p)) (sid : ∀ p, S p)

set_option maxHeartbeats 700000 in
theorem lookup_mixed (p : X) (t : MixedCoefficients (codes p) (coords p) c Q) :
    lookup codes coords sid p (mixedBank (codes p) (coords p) t) =
      mixedTable (codes p) (coords p) (sid p) t := by
  funext ⟨j,x⟩
  have hi : (ForeignSeed.cell (j,x)).2.1 = j := by
    rcases x with ⟨port,u⟩
    cases port <;> rfl
  unfold lookup mixedTable
  apply ForeignSeed.reshape_local
  by_cases h : j = sid p
  · simp only [nativeRoute,decodeAddress_encode,hi,ite_eq_left h,mixedBank_get]
    exact target_entry (codes p) (coords p) t (ForeignSeed.cell (j,x)).1 (ForeignSeed.cell (j,x)).2.2
  · simp only [nativeRoute,decodeAddress_encode,hi,ite_eq_right h,mixedBank_get]
    exact foreign_entry (codes p) (coords p) t (ForeignSeed.cell (j,x)).1 (ForeignSeed.cell (j,x)).2

end Lookup
end QromOT.BatchOT.Global.CertifiedFixed
