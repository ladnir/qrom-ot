module

public import QromOT.Security.OracleSimulation.PassiveReduction
public import QromOT.Security.OracleSimulation.PassiveBudget

/-! # Native call bounds for the passive compact key reduction -/

@[expose] public section

namespace QromOT.BatchOTq.Compact.PassiveReduction

open QromOT.BatchOT QromOT.BatchOT.CorruptSender QromOT.BatchOT.Passive QromOT.BatchOTq
  QromOT.BatchOTq.Sender QromOT.BatchOTq.Passive QromOT.BatchOTq.Receiver.Rows
  Cslib Cslib.Quantum Cslib.Crypto.Protocols.UC Cslib.Crypto.Protocols.UC.Quantum
open OracleComp (IsQueryBounded IsCostBounded)

variable {P : Params}

/-- Packet lookups, one digest, the two tag tables, and both pads per OT. -/
def reads (P : Params) := 5 * Fintype.card P.Row + 2 * Fintype.card P.Check + 2 * P.n + 4

theorem readKeyView_bound {V : Type} (dflt : P.Table) (H : RowHiding P) (c : Coins H) :
    IsQueryBounded (readKeyView (W := V) dflt H c.n c.b c.sc c.ρ c.ab c.tl) (reads P) := by
  let f := firstFlight c.n
  have hp := (readEval_isBounded (V := V) dflt (packetReads f) (packetReads₂ f)
    (fun T => tailPacket H ∅ T c.sc f (honestLabels c.sc) c.tl) _ (packetReads₂_card_le f)).mono
    (Nat.add_le_add_right (packetReads_card_le f) _)
  have ht₁ : (tagReads (P := P) c.ρ).card ≤ 2 := (Finset.card_insert_le _ _).trans (by simp)
  have ht₂ (T : P.Table) : (tagReads₂ c.sc c.ρ T).card ≤ 2 * Fintype.card P.Check := by
    unfold tagReads₂
    exact Finset.card_image_le.trans (by simp [Nat.mul_comm])
  have ht := (readEval_isBounded (V := V) dflt (tagReads c.ρ) (tagReads₂ c.sc c.ρ)
    (fun T => (Sender.tags T c.sc c.ρ, Sender.delta T c.sc c.ρ)) _ ht₂).mono
    (Nat.add_le_add_right ht₁ _)
  have hpad (Δ : P.L) := (readEval_isBounded (V := V) dflt (padAddresses c.sc c.ab Δ) (fun _ => ∅)
    (fun T => padsAt T c.sc c.ab Δ) 0 (fun _ => by simp)).mono
    (show (padAddresses c.sc c.ab Δ).card + 0 ≤ P.n * 2 by
      simpa only [Nat.add_zero] using padAddresses_card_le c.sc c.ab Δ)
  unfold readKeyView
  refine (hp.bind (m := 1 + ((2 + 2 * Fintype.card P.Check) + (P.n * 2 + 0))) fun p => ?_).mono ?_
  · have hb : IsQueryBounded (readBind (V := V) p) 1 := IsCostBounded.query _
    exact hb.bind fun _ => ht.bind fun x => (hpad x.2).bind fun _ => IsCostBounded.pure _ 0
  · unfold reads
    omega

private theorem double_cost {ι α : Type} {I : ι → Type} {z : OracleComp I α} {n : ℕ}
    (h : IsQueryBounded z n) : IsCostBounded (fun _ => 2) z (2 * n) := by
  induction h with
  | pure => exact .pure _ _
  | liftBind q cont n _ ih =>
    exact (IsCostBounded.liftBind (cost := fun _ => 2) q cont _ ih).mono (by omega)

/-- A patched coherent call can make one routed call and one local gate call. -/
theorem patched_bound {V α : Type} (w : Writes P) (p : ProbOracleComp (ROPorts P V) α) {n : ℕ}
    (hp : IsQueryBounded p n) : IsQueryBounded (patched w p) (2 * n) := by
  apply ProbOracleComp.isQueryBounded_simulate_withSamples (handler := liftImports (fun _ : KeyQ => Empty) (KeySpec P))
  · rintro (op | ⟨i, v⟩) <;> exact IsCostBounded.query _
  rw [ProbOracleComp.simulate, OracleComp.substitute_eq_interpret]
  refine IsCostBounded.interpret (fun q => ?_) (double_cost hp)
  rcases q with n | op | ⟨i, e⟩
  · exact (isQueryBounded_sample (IsCostBounded.query (spec := unifSpec) n)).mono (by decide)
  · exact (IsCostBounded.query _).mono (by decide)
  · apply (OracleComp.isCostBounded_map_iff _ _ _).mpr
    apply ProbOracleComp.isQueryBounded_simulate_withSamples _
      ((patchProtocol_isBounded w.main (fun _ => none)).2 i ())
    rintro (op | ⟨j, wires⟩) <;> exact IsCostBounded.query _

variable [Nonempty P.Table]

theorem ready_bound {V : Type} (H : RowHiding P) (s : State H) :
    IsQueryBounded (ready (V := V) H s) (1 + 2 * reads P) := by
  cases s with
  | inr => exact .pure _ _
  | inl c =>
    apply IsCostBounded.bind (IsCostBounded.query _) (m := 2 * reads P)
    intro ch
    exact ((patched_bound _ _ (readKeyView_bound dfltTable H c)).bind (m := 0) fun _ => .pure _ _).mono
      (by omega)

theorem step_bound (w : Writes P) (q : PIdx P) (s : Warm P) : IsQueryBounded (step w q s) 2 := by
  rcases q with ⟨i, x⟩ | z | z
  · exact .pure _ _
  · exact .pure _ _
  · cases z with
    | ro c => exact (patched_bound w _ (IsCostBounded.query _)).bind (m := 0) fun _ => .pure _ _
    | read | inject => exact .pure _ _
    | deliver i =>
      apply (OracleComp.isCostBounded_map_iff _ _ _).mpr
      exact (isQueryBounded_sample (Passive.Key.netC_isQueryBounded (.deliver i) _)).mono (by decide)

variable [Nonempty P.Seed] [Nonempty P.OutSeed] [Nonempty {Δ : P.L // P.π Δ = 1}]
  [Nonempty P.Salt] [Nonempty P.Offset] [Nonempty P.OutSalt]

def budget (P : Params) (ck ce : ℕ) := Fintype.card P.Row * (ck + ce) + 15 + 2 * reads P + 3

theorem controller_bound {encS : ProbComp P.EncCoins} {keyS : ProbComp P.KeyCoins} (H : RowHiding P)
    {ck ce : ℕ} (hk : IsQueryBounded keyS ck) (he : IsQueryBounded encS ce) :
    (controller encS keyS H).IsBounded (budget P ck ce) := by
  refine ⟨(OracleComp.isCostBounded_map_iff _ _ _).mpr ?_, fun q s => ?_⟩
  · have u := uniform_isQueryBounded
    have hkc := samplePi_isQueryBounded (ι := P.Row) hk
    have hsc := sendCoinsS_isQueryBounded he
    refine ((u _).bind fun _ => (u _).bind fun _ => hkc.bind fun _ => (u _).bind fun _ =>
      (u _).bind fun _ => (u _).bind fun _ => hsc.bind fun _ => (u _).bind fun _ =>
      (u _).bind fun _ => (u _).bind fun _ => (u _).bind fun _ => IsCostBounded.pure _ 0).mono ?_
    unfold budget
    rw [Nat.mul_add]
    omega
  · exact ((ready_bound H s).bind fun x => (step_bound x.1 q x.2).bind (m := 0) fun _ => .pure _ _).mono
      (by unfold budget; omega)

/-- This count includes the first challenge call, the two compressed registers' read and query
operations, and the adapter's local gates. -/
theorem compact_bound {encS : ProbComp P.EncCoins} {keyS : ProbComp P.KeyCoins} (H : RowHiding P)
    {ck ce : ℕ} (hk : IsQueryBounded keyS ck) (he : IsQueryBounded encS ce) :
    (compact encS keyS H).IsBounded (budget P ck ce * 4 + 3) := by
  let := mainNonempty P
  let := mainDecEq P
  have hm := compressedRO_bound P.Val (decode P.Addr) (mainEnc P)
  have hb := compressedRO_bound (fun _ : P.Packet => BitVec P.wb) (decode P.Packet) (bindEnc P)
  have hp := QMachine.Parallel.isBounded_of_bounds (A := compressedMain P) (B := compressedBind P)
    (a₀ := 0) (b₀ := 0) (.pure _ _) (.pure _ _) hm.2 hb.2
  exact (controller_bound H hk he).comp (keepRight_bound _ (fun _ : KeyQ => Empty) (KeySpec P) hp)

end QromOT.BatchOTq.Compact.PassiveReduction
