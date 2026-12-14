module

public import QromOT.Security.OracleSimulation.OutputPads
public import QromOT.Algebra.Sender.Sim

/-!
# A finite read schedule for the corrupt-sender simulator's decision

The first round reads the shared setup, check expansion and tweak. These fix all row differences
and check labels. The second round reads the tag bit for each original check and its shift by
each candidate row difference. No enumeration of choice vectors or label values is required.
-/

@[expose] public section

namespace QromOT.BatchOTq.Compact

open QromOT.BatchOT QromOT.BatchOT.CorruptSender Cslib Cslib.Crypto.Protocols.UC

variable {P : Params}

def decisionHeader (ρ : P.Seed) : Finset P.Addr :=
  {⟨.setupShared, ()⟩, ⟨.checkExp, ρ⟩, ⟨.tweakExp, ρ⟩}

def decisionPoint (V : View P) (ρ : P.Seed) (k : P.Row → ZMod 2 → P.KeyCoins)
    (f : P.Flight4) (b : P.Row → ZMod 2) (ij : Option P.Row × P.Check) : P.Addr :=
  let j := ij.2
  let y := checkLab V k f.1 b j
  match ij.1 with
  | none => ⟨.bit, (f.1.1, ρ, j, P.π y, y)⟩
  | some i => ⟨.bit, (f.1.1, ρ, j, P.π y + 1, y + diff V k f.1 i)⟩

/-- All second-round reads, including the original accepting branch. -/
def decisionTags (V : View P) (ρ : P.Seed) (k : P.Row → ZMod 2 → P.KeyCoins)
    (f : P.Flight4) (b : P.Row → ZMod 2) : Finset P.Addr :=
  Finset.univ.image (decisionPoint V ρ k f b)

theorem decisionTags_card (V : View P) (ρ : P.Seed) (k : P.Row → ZMod 2 → P.KeyCoins)
    (f : P.Flight4) (b : P.Row → ZMod 2) :
    (decisionTags V ρ k f b).card ≤ (Fintype.card P.Row + 1) * Fintype.card P.Check := by
  simpa [decisionTags, Fintype.card_prod] using Finset.card_image_le
    (s := Finset.univ) (f := decisionPoint V ρ k f b)

private theorem header_eq {T T' : P.Table} (ρ : P.Seed)
    (h : ∀ x ∈ decisionHeader ρ, T' x = T x) :
    T'.shared = T.shared ∧ T'.checkExp ρ = T.checkExp ρ ∧ T'.tweakExp ρ = T.tweakExp ρ :=
  ⟨h _ (by simp [decisionHeader]), h _ (by simp [decisionHeader]), h _ (by simp [decisionHeader])⟩

private theorem points_congr {T T' : P.Table} (ρ : P.Seed) (k : P.Row → ZMod 2 → P.KeyCoins)
    (f : P.Flight4) (b : P.Row → ZMod 2) (h : ∀ x ∈ decisionHeader ρ, T' x = T x) :
    decisionTags (T'.viewAt f.1.1 ρ) ρ k f b = decisionTags (T.viewAt f.1.1 ρ) ρ k f b := by
  obtain ⟨hs,hc,ht⟩ := header_eq ρ h
  apply congrArg (fun m : Option P.Row × P.Check → P.Addr => Finset.univ.image m)
  funext ⟨i,j⟩
  let V := T.viewAt f.1.1 ρ
  let V' := T'.viewAt f.1.1 ρ
  have hl : labelsAt V' k f.1 b = labelsAt V k f.1 b := by
    funext a
    simp [V', V, CorruptSender.labelsAt, branchLabel, Params.Table.viewAt, hs, ht]
  have hy : checkLab V' k f.1 b j = checkLab V k f.1 b j := by
    simp only [checkLab, hl, show V'.checkVal = V.checkVal from hc]
  have hd (a : P.Row) : diff V' k f.1 a = diff V k f.1 a := by
    simp [V', V, diff, branchLabel, Params.Table.viewAt, hs, ht]
  change decisionPoint V' ρ k f b _ = decisionPoint V ρ k f b _
  cases i <;> simp [decisionPoint, hy, hd]

/-- The three uses of the table at the decision: rejection, extracted class, and output labels. -/
def decisionData (cfg : SimConfig P) (V : View P) (k : P.Row → ZMod 2 → P.KeyCoins)
    (f : P.Flight4) (b : P.Row → ZMod 2) (ab : P.OutSeed) :=
  (passes V k f b, findClass cfg V k f b, outLabel V k f b ab)

private theorem data_congr {T T' : P.Table} (cfg : SimConfig P) (ρ : P.Seed)
    (k : P.Row → ZMod 2 → P.KeyCoins) (f : P.Flight4) (b : P.Row → ZMod 2) (ab : P.OutSeed)
    (h₁ : ∀ x ∈ decisionHeader ρ, T' x = T x)
    (h₂ : ∀ x ∈ decisionTags (T.viewAt f.1.1 ρ) ρ k f b, T' x = T x) :
    decisionData cfg (T'.viewAt f.1.1 ρ) k f b ab =
      decisionData cfg (T.viewAt f.1.1 ρ) k f b ab := by
  obtain ⟨hs,hc,ht⟩ := header_eq ρ h₁
  let V := T.viewAt f.1.1 ρ
  let V' := T'.viewAt f.1.1 ρ
  have hl : labelsAt V' k f.1 b = labelsAt V k f.1 b := by
    funext a
    simp [V', V, CorruptSender.labelsAt, branchLabel, Params.Table.viewAt, hs, ht]
  have hy (j : P.Check) : checkLab V' k f.1 b j = checkLab V k f.1 b j := by
    simp only [checkLab, hl, show V'.checkVal = V.checkVal from hc]
  have hd (i : P.Row) : diff V' k f.1 i = diff V k f.1 i := by
    simp [V', V, diff, branchLabel, Params.Table.viewAt, hs, ht]
  have hplain (j : P.Check) := h₂ _ (Finset.mem_image_of_mem (decisionPoint V ρ k f b)
    (Finset.mem_univ (none, j)))
  have hshift (i : P.Row) (j : P.Check) := h₂ _ (Finset.mem_image_of_mem (decisionPoint V ρ k f b)
    (Finset.mem_univ (some i, j)))
  change decisionData cfg V' k f b ab = decisionData cfg V k f b ab
  have he (j : P.Check) : V'.bit j _ (checkLab V k f.1 b j) =
      V.bit j (P.π (checkLab V k f.1 b j)) _ := hplain j
  have he' (i : P.Row) (j : P.Check) : V'.bit j _ (checkLab V k f.1 b j + diff V k f.1 i) =
      V.bit j (P.π (checkLab V k f.1 b j) + 1) _ := hshift i j
  have hp : passes V' k f b = passes V k f b := by simp only [passes, hy, he]
  have hf : findClass cfg V' k f b = findClass cfg V k f b := by
    simp only [findClass, hd, tagCond, hy, he', show V'.checkVal = V.checkVal from hc]
    rfl
  have ho : outLabel V' k f b ab = outLabel V k f b ab := by
    funext j
    simp only [outLabel, hl]
  exact congrArg₂ Prod.mk hp (congrArg₂ Prod.mk hf ho)

/-- Running the decision with the scheduled reads recovers the old table result for every
flight, including flights for which the receiver will reject. -/
theorem runFrom_readDecision {W ι : Type} {I : ι → Type} {M : Machine I (ROPorts P W)}
    {T : P.Table} {Hb : P.BindTable} {s : M.State} (h : AnswersReads M T Hb s)
    (dflt : P.Table) (cfg : SimConfig P) (ρ : P.Seed) (k : P.Row → ZMod 2 → P.KeyCoins)
    (f : P.Flight4) (b : P.Row → ZMod 2) (ab : P.OutSeed) :
    M.runFrom (readEval dflt (decisionHeader ρ)
      (fun t => decisionTags (t.viewAt f.1.1 ρ) ρ k f b)
      (fun t => decisionData cfg (t.viewAt f.1.1 ρ) k f b ab)) s =
      pure (decisionData cfg (T.viewAt f.1.1 ρ) k f b ab, s) :=
  runFrom_readEval h _ _ _ _ (fun _ => points_congr ρ k f b)
    (fun _ => data_congr cfg ρ k f b ab)

/-- Three header reads and at most one tag per check for each candidate row and the original
choice. This counts main-table reads; the packet-hash read belongs to a different oracle. -/
theorem readDecision_isBounded {W : Type} (dflt : P.Table) (cfg : SimConfig P)
    (ρ : P.Seed) (k : P.Row → ZMod 2 → P.KeyCoins) (f : P.Flight4)
    (b : P.Row → ZMod 2) (ab : P.OutSeed) :
    OracleComp.IsQueryBounded (readEval (V := W) dflt (decisionHeader ρ)
      (fun t => decisionTags (t.viewAt f.1.1 ρ) ρ k f b)
      (fun t => decisionData cfg (t.viewAt f.1.1 ρ) k f b ab))
      (3 + (Fintype.card P.Row + 1) * Fintype.card P.Check) := by
  have hs : (decisionHeader (P := P) ρ).card ≤ 3 := by
    unfold decisionHeader
    calc _ ≤ _ := Finset.card_insert_le _ _
         _ ≤ _ := Nat.add_le_add_right (Finset.card_insert_le _ _) 1
         _ = _ := by simp
  exact (readEval_isBounded _ _ _ _ _
    (fun _ => decisionTags_card _ _ _ _ _)).mono (Nat.add_le_add_right hs _)

end QromOT.BatchOTq.Compact
