import CslibFrontier.Crypto.Protocols.UC.Quantum.QPT.Closed
import CslibFrontier.Crypto.Protocols.UC.Quantum.PureState
import CslibFrontier.Computability.Circuit.Quantum.PhaseCode

/-! # Direct issue of elementary gates on a subregister of an open UC machine -/

noncomputable section
namespace QromOT.BatchOT.Global.CertifiedGate

open Cslib Cslib.Quantum Cslib.Probability Cslib.Crypto.Protocols.UC Cslib.Crypto.Protocols.UC.Quantum
open Turing.MultiTapeTM

variable {W ι : Type} {L I : ι → Type} {n : ℕ}

def issueCodes (e : Fin n ↪ W) : List PhaseGateCode → ProbOracleComp (QPorts W L I) Unit
  | [] => pure ()
  | c :: cs =>
    match c.toPlacedGate? n with
    | some g => PFunctor.FreeM.liftBind (.inr (.inl ⟨g.arity,
        g.wires.trans e, .unitary g.gate⟩)) fun _ => issueCodes e cs
    | none => issueCodes e cs

theorem elementary (e : Fin n ↪ W) (cs : List PhaseGateCode) :
    OracleComp.QueriesSatisfy IsElementaryReq (issueCodes (L := L) (I := I) e cs) := by
  induction cs with
  | nil => exact .pure _
  | cons c cs ih =>
    rw [issueCodes]
    cases h : c.toPlacedGate? n with
    | none => exact ih
    | some g =>
      exact OracleComp.QueriesSatisfy.liftBind_iff.mpr ⟨show Elementary g.gate from ⟨_,c,g,h,rfl⟩,fun _ => ih⟩


/-- Issue the already canonical gate codes as device commands, in list order. -/
def issueWordCodes {Ch : Type} :
    List PhaseGateCode → FunctionOracleComp (DeviceOperation ⊕ Ch) Unit
  | [] => pure ()
  | c :: cs => DeviceProgram.gate c >>= fun _ => issueWordCodes cs

/-- A register containing all operands of a code. It depends only on the code. -/
def gateCodeWidth (c : PhaseGateCode) : ℕ := (c.gate.target :: c.gate.controls).sum + 1

theorem lt_gateCodeWidth {c : PhaseGateCode} {j : ℕ}
    (hj : j ∈ c.gate.target :: c.gate.controls) : j < gateCodeWidth c :=
  Nat.lt_succ_of_le (List.le_sum_of_mem hj)

/-- Lower a code into the actual device code chosen by CSLib's typed lowering.
Malformed codes are omitted. The width here is only a bound for interpreting the operands. -/
noncomputable def canonicalGateCode? (c : PhaseGateCode) : Option PhaseGateCode :=
  (c.toPlacedGate? (gateCodeWidth c)).map fun g =>
    gateCodeAt g.gate (fun i => (g.wires i : ℕ))


private theorem placed_wire_mem {m : ℕ} {c : PhaseGateCode} {g : PlacedGate m}
    (hg : c.toPlacedGate? m = some g) (i : Fin g.arity) :
    (g.wires i : ℕ) ∈ c.gate.target :: c.gate.controls := by
  obtain ⟨p, h, t, cs⟩ := c
  rcases cs with _ | ⟨a, _ | ⟨b, _ | ⟨d, ds⟩⟩⟩ <;>
    cases p <;> cases h <;>
    simp only [PhaseGateCode.toPlacedGate?, GateCode.toPlacedGate?, reduceCtorEq] at hg
  all_goals
    obtain ⟨_, ⟨rfl⟩⟩ := Option.dite_none_right_eq_some.mp hg
    fin_cases i <;> first
      | exact List.mem_cons_self
      | exact List.mem_cons_of_mem _ List.mem_cons_self
      | exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)

private theorem wellFormed_of_remapCode {n m : ℕ} {c : PhaseGateCode} {φ : ℕ → ℕ}
    (hbound : ∀ j ∈ c.gate.target :: c.gate.controls, j < n)
    (hc : (c.relabel φ).WellFormed m) : c.WellFormed n := by
  obtain ⟨p, h, t, cs⟩ := c
  have hnd (hm : (φ t :: cs.map φ).Nodup) : (t :: cs).Nodup := List.Nodup.of_map φ hm
  cases p <;> cases h
  · simp only [PhaseGateCode.relabel, GateCode.relabel, PhaseGateCode.WellFormed, GateCode.WellFormed, List.length_map] at hc ⊢
    exact ⟨hc.1, hnd hc.2.1, hbound⟩
  · simp only [PhaseGateCode.relabel, GateCode.relabel, PhaseGateCode.WellFormed, GateCode.WellFormed, List.map_eq_nil_iff] at hc ⊢
    exact ⟨hbound _ List.mem_cons_self, hc.2⟩
  · simp only [PhaseGateCode.relabel, GateCode.relabel, PhaseGateCode.WellFormed, List.length_map] at hc ⊢
    exact ⟨hc.1, hnd hc.2.1, hbound⟩
  · simp only [PhaseGateCode.relabel, GateCode.relabel, PhaseGateCode.WellFormed, List.length_map] at hc ⊢
    exact ⟨hc.1, hnd hc.2.1, hbound⟩

private theorem canonicalGateCode?_remapCode_none {n : ℕ} {c : PhaseGateCode} {φ : ℕ → ℕ}
    (hbound : ∀ j ∈ c.gate.target :: c.gate.controls, j < n)
    (hg : c.toPlacedGate? n = none) : canonicalGateCode? (c.relabel φ) = none := by
  unfold canonicalGateCode?
  cases h : (c.relabel φ).toPlacedGate? (gateCodeWidth (c.relabel φ)) with
  | none => rfl
  | some g =>
    have hw := PhaseGateCode.isSome_toPlacedGate?_iff.mp (by rw [h]; rfl)
    have hb := PhaseGateCode.isSome_toPlacedGate?_iff.mpr (wellFormed_of_remapCode hbound hw)
    simp [hg] at hb

private theorem canonicalGateCode?_remapCode_some (e : Fin n ↪ W) (pos : WirePos W)
    {c : PhaseGateCode} {φ : ℕ → ℕ} (hφ : ∀ j : Fin n,
      φ j = pos (e j)) {g : PlacedGate n}
    (hg : c.toPlacedGate? n = some g) :
    canonicalGateCode? (c.relabel φ) =
      some (gateCodeAt g.gate (fun i => pos (e (g.wires i)))) := by
  have hlt i : φ (g.wires i) < gateCodeWidth (c.relabel φ) := by
    apply lt_gateCodeWidth
    have hm := List.mem_map_of_mem (f := φ) (placed_wire_mem hg i)
    obtain ⟨p, h, t, cs⟩ := c
    exact hm
  have hinj i j (h : φ (g.wires i) = φ (g.wires j)) : i = j := by
    rw [hφ, hφ] at h
    exact g.wires.injective (e.injective (pos.injective h))
  let w : Fin g.arity ↪ Fin (gateCodeWidth (c.relabel φ)) :=
    ⟨fun i => ⟨φ (g.wires i), hlt i⟩, fun i j h => hinj i j (congrArg Fin.val h)⟩
  unfold canonicalGateCode?
  rw [PhaseGateCode.toPlacedGate?_relabel_of_eq_some hg φ w (fun _ => rfl), Option.map_some]
  apply congrArg some
  exact congrArg (gateCodeAt g.gate) (funext fun i => hφ (g.wires i))

/-- Typed issuance skips malformed codes, and lowering the accepted ones gives their canonical
device codes on the remapped positions. Only the indices present in the codes need to be in range. -/
theorem qLowerWith_issueCodes (e : Fin n ↪ W) (word : WordInterface I)
    {card : ι → ℕ} (lend : ∀ i, L i ≃ Fin (card i)) (pos : WirePos W) (limit : ℕ)
    (cs : List PhaseGateCode) (φ : ℕ → ℕ)
    (hφ : ∀ j : Fin n, φ j = pos (e j))
    (hbounded : ∀ c ∈ cs, ∀ j ∈ c.gate.target :: c.gate.controls, j < n) :
    qLowerWith word lend pos limit
      (issueCodes e cs) = issueWordCodes (cs.filterMap (canonicalGateCode? ∘ (fun g : PhaseGateCode => g.relabel φ))) := by
  induction cs with
  | nil => rfl
  | cons c cs ih =>
    have htail := ih fun c hc => hbounded c (List.mem_cons_of_mem _ hc)
    simp only [issueCodes, List.filterMap_cons, Function.comp_apply]
    cases hg : c.toPlacedGate? n with
    | none =>
      rw [canonicalGateCode?_remapCode_none (hbounded c List.mem_cons_self) hg]
      exact htail
    | some g =>
      have hU : Elementary g.gate := ⟨_, c, g, hg, rfl⟩
      rw [canonicalGateCode?_remapCode_some e pos hφ hg]
      simp only [issueWordCodes]
      let w := g.wires.trans e
      let op : QOp W := ⟨g.arity, w, .unitary g.gate⟩
      change qLowerWith word lend pos limit
        (ProbOracleComp.query (spec := QPorts W L I) (.inl op) >>= fun _ => issueCodes e cs) = _
      rw [qLowerWith_bind, htail]
      simp only [qLowerWith, ProbOracleComp.simulate_query]
      change (lowerOp (Ch := word.Channel) pos ⟨g.arity, w, .unitary g.gate⟩ >>= _) = _
      rw [lowerOp_unitary _ _ hU]
      rfl

end QromOT.BatchOT.Global.CertifiedGate
