import QromOT.Grouped.Certified.Reduction.Gate.BudgetAux.View
import QromOT.Grouped.Certified.Reduction.Gate.Spike
import QromOT.Efficiency.Oracle.Gate.Guard

/-! # X4g3: budget and polynomial time of the clean gate

Mirror of the binary `Oracle/Gate/Budget.lean` (`GateBudget`, `senderPlan_bound`) and of the use
of `CertifiedGate.guarded_ppt` in `Sampling/SenderEval.lean`, for the four-way gate family
`GateCircuit Sid` (X4g1).

* `CircuitBudget D`: two polynomials bounding the scratch (`D.work`) and the gate count of every
  member in the length of its encoded parameter (`circuitBudget`, from `gateCircuit_bounds`).
* `gatePlan_bound`, `gatePlan_answer`: at the parameter `gateParam k sid c c' l l'` (seeds of
  `m`, `m'` coefficients, overlays of at most `n`, `n'` entries) the compiled plan implements the
  gate reply (resp. the caller's oracle answer, `gateReply_param`) with scratch
  `budget.work.eval (gateCap Sid k m m' n n')` and at most `budget.gates.eval (gateCap …)` gates.
  `gateParam_work` is the scratch hypothesis of `gate_run`.
* `gateBudget_poly`, `senderBudget_poly`: for polynomial degrees and overlay sizes (the sender
  test: `degree k (Q k)` and `2 * Q k`), both are bounded by one polynomial in `k`, so the machine
  may allocate `p.eval k` scratch wires before seeing anything but `k`.
* **`gate_guarded_ppt`**: issuing the compiled gate codes of a polynomial-time parameter with a
  polynomial-time scratch size, lowered with private scratch, is oracle polynomial time
  (`CertifiedGate.guarded_ppt`). `view_guarded_ppt`: the same for the parameter `viewParam` of a
  classical table view (`BudgetAux/View.lean`) and scratch `p.eval k`.
* `view_run`: the issued gate of a view of typed seeds (`TableView.ofSeeds`) is the caller's
  oracle gate on its `table` and foreign `base`.
-/
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1600000
set_option synthInstance.maxSize 4096
namespace QromOT.BatchOT.Grouped.Lattice.Certified.Gate
open Cslib Cslib.Quantum Cslib.Crypto.Protocols.UC Cslib.Crypto.Protocols.UC.Quantum
open Cslib.Probability Turing.MultiTapeTM ComputableInPolyTime
open QromOT.BatchOTq QromOT.BatchOT.Grouped.Shape QromOT.BatchOT.Grouped.Shape.Encoding
open QromOT.BatchOT.Grouped.Lattice.FourWay QromOT.BatchOT.Grouped.Lattice.Certified.Seeded
open QromOT.BatchOT.Global QromOT.BatchOT.Global.CertifiedGate
open FS.Seeded FS.Growing

variable {Sid : Type} [Session Sid]

/-! ### The budget -/

/-- **Polynomial scratch and gate budget of the gate family**, in the length of the encoded
parameter. -/
structure CircuitBudget (D : GateCircuit Sid) where
  work : Polynomial ℕ
  gates : Polynomial ℕ
  bound : ∀ g : GateData, D.work g ≤ work.eval (gateEncoding g).length ∧
    (D.gates g).length ≤ gates.eval (gateEncoding g).length

theorem circuitBudget (D : GateCircuit Sid) : Nonempty (CircuitBudget D) := by
  obtain ⟨u, v, h⟩ := gateCircuit_bounds D
  exact ⟨⟨u, v, fun g => ⟨by have := (h g).1; omega, (h g).2⟩⟩⟩

/-- **The compiled plan at the cap.** -/
theorem gatePlan_bound {D : GateCircuit Sid} (budget : CircuitBudget D) (k : ℕ) (sid : Sid)
    {m m' : ℕ} (c : Seed (polyHashes k) m) (c' : ForeignSeed (polyForeign Sid k) m')
    (l : List (Entry k)) (l' : List (ForeignEntry Sid k)) {n n' : ℕ} (hl : l.length ≤ n)
    (hl' : l'.length ≤ n') :
    let cap := gateCap Sid k m m' n n'
    let plan := compile D (gateParam k sid c c' l l')
    plan.impl (gateReply Sid (gateParam k sid c c' l l')) (budget.work.eval cap) ∧
      plan.gates.length ≤ budget.gates.eval cap := by
  have hcap := (gateParam_length k sid c c' l l').trans (gateCap_mono le_rfl le_rfl hl hl')
  have hb := budget.bound (gateParam k sid c c' l l')
  exact ⟨⟨hb.1.trans (budget.work.eval_mono hcap), D.correct _⟩,
    hb.2.trans (budget.gates.eval_mono hcap)⟩

/-- **The scratch hypothesis of `gate_run`** from the cap. -/
theorem gateParam_work {D : GateCircuit Sid} (budget : CircuitBudget D) (k : ℕ) (sid : Sid)
    {m m' : ℕ} (c : Seed (polyHashes k) m) (c' : ForeignSeed (polyForeign Sid k) m')
    (l : List (Entry k)) (l' : List (ForeignEntry Sid k)) {n n' s : ℕ} (hl : l.length ≤ n)
    (hl' : l'.length ≤ n') (hs : budget.work.eval (gateCap Sid k m m' n n') ≤ s) :
    D.work (gateParam k sid c c' l l') ≤ s :=
  (gatePlan_bound budget k sid c c' l l' hl hl').1.1.trans hs

/-- **The compiled plan implements the caller's oracle** with scratch `s` above the cap. -/
theorem gatePlan_answer [DecidableEq Sid] {D : GateCircuit Sid} (budget : CircuitBudget D)
    (k : ℕ) (sid : Sid) {m m' : ℕ} (c : Seed (polyHashes k) m)
    (c' : ForeignSeed (polyForeign Sid k) m') (l : List (Entry k))
    (l' : List (ForeignEntry Sid k)) {n n' s : ℕ} (hl : l.length ≤ n) (hl' : l'.length ≤ n')
    (hs : budget.work.eval (gateCap Sid k m m' n n') ≤ s) :
    (compile D (gateParam k sid c c' l l')).impl
      ((encoding (Sid := Sid) k).answerAt sid (overlay l (Seeded.table (polyHashes k) c))
        (foreignAnswer k (foreignOverlay l' (foreignTable (polyForeign Sid k) c')))) s := by
  rw [← gateReply_param]
  exact ⟨gateParam_work budget k sid c c' l l' hl hl' hs, D.correct _⟩

/-! ### Polynomial in the security parameter -/

variable (Sid) in
/-- **One polynomial in `k` bounds scratch and gate count** when the seed degrees and the overlay
sizes are polynomial. -/
theorem gateBudget_poly {D : GateCircuit Sid} (budget : CircuitBudget D) {m m' n n' : ℕ → ℕ}
    (hm : PolynomiallyBounded m) (hm' : PolynomiallyBounded m') (hn : PolynomiallyBounded n)
    (hn' : PolynomiallyBounded n') :
    ∃ p : Polynomial ℕ, ∀ k,
      budget.work.eval (gateCap Sid k (m k) (m' k) (n k) (n' k)) ≤ p.eval k ∧
        budget.gates.eval (gateCap Sid k (m k) (m' k) (n k) (n' k)) ≤ p.eval k := by
  have hc := gateCap_poly Sid hm hm' hn hn'
  obtain ⟨p, hp⟩ := (((PolynomiallyBounded.polynomial_eval budget.work).comp hc).add
    ((PolynomiallyBounded.polynomial_eval budget.gates).comp hc)).exists_polynomial_le
  refine ⟨p, fun k => ?_⟩
  have := (hp k).2
  constructor <;> omega

variable (Sid) in
/-- **The budget of the sender test**: local seeds of degree `degree k (Q k)`, foreign seeds of
degree `2 * Q k`, overlays of polynomial size. -/
theorem senderBudget_poly {D : GateCircuit Sid} (budget : CircuitBudget D) {Q n n' : ℕ → ℕ}
    (hQ : PolynomiallyBounded Q) (hn : PolynomiallyBounded n) (hn' : PolynomiallyBounded n') :
    ∃ p : Polynomial ℕ, ∀ k,
      budget.work.eval (gateCap Sid k (degree k (Q k)) (2 * Q k) (n k) (n' k)) ≤ p.eval k ∧
        budget.gates.eval (gateCap Sid k (degree k (Q k)) (2 * Q k) (n k) (n' k)) ≤ p.eval k :=
  gateBudget_poly Sid budget (degree_poly hQ) ((PolynomiallyBounded.const 2).mul hQ) hn hn'

/-! ### Polynomial time of the issued gate -/

/-- **The guarded issue of the gate family is oracle polynomial time** (`guarded_ppt`): for a
polynomial-time parameter and scratch size, lowering the issued gate codes with private scratch. -/
theorem gate_guarded_ppt (D : GateCircuit Sid) {B : Type} {e : B ↪ List Bool} {s : B → ℕ}
    {input : B → GateData} (hi : ComputableInPolyTime input e gateEncoding)
    (hs : ComputableInPolyTime s e encUnary)
    {ι : Type} {L I : ι → Type} (word : WordInterface I) {c : ι → ℕ}
    (lend : ∀ j, L j ≃ Fin (c j)) (limit : B → ℕ) :
    IsOraclePPTOn (Operation := DeviceOperation ⊕ word.Channel) e encUnit (fun i =>
      qLowerWith word lend (WirePos.frame (Fin.valEmbedding : Fin (s i) ↪ ℕ)
        (gateInput Sid (input i) + gateOutput (input i)) (Equiv.refl _)) (limit i)
        ((compile D (input i)).issue (s i))) :=
  guarded_ppt D hi hs word lend limit

/-- **The guarded issue at a table view** with polynomial scratch `p.eval k`. -/
theorem view_guarded_ppt (D : GateCircuit Sid) (sid : Sid) (p : Polynomial ℕ) {β : Type}
    {j : β ↪ List Bool} {f : β → TableView Sid} (hf : ComputableInPolyTime f j (TableView.enc Sid))
    {rows : β → Rows} (hr : ComputableInPolyTime rows j rowsEncoding)
    {ι : Type} {L I : ι → Type} (word : WordInterface I) {c : ι → ℕ}
    (lend : ∀ j, L j ≃ Fin (c j)) (limit : β → ℕ) :
    IsOraclePPTOn (Operation := DeviceOperation ⊕ word.Channel) j encUnit (fun b =>
      qLowerWith word lend (WirePos.frame (Fin.valEmbedding : Fin (p.eval (f b).k) ↪ ℕ)
        (gateInput Sid (viewParam sid (f b) (rows b)) + gateOutput (viewParam sid (f b) (rows b)))
        (Equiv.refl _)) (limit b)
        ((compile D (viewParam sid (f b) (rows b))).issue (p.eval (f b).k))) :=
  gate_guarded_ppt D (viewParam_ppt sid hf hr) ((unary_eval p).comp (TableView.k_ppt.comp hf))
    word lend limit

/-! ### The issued gate of a view -/

variable {W Ref : Type} [Wires W] [Fintype Ref] [DecidableEq Ref]

/-- **The issued gate of a table view of typed seeds is the caller's oracle gate on the view's
table and foreign base.** -/
theorem view_run [DecidableEq Sid] {D : GateCircuit Sid} (budget : CircuitBudget D) (sid : Sid)
    (k : ℕ) {m m' : ℕ} (c : Seed (polyHashes k) m) (c' : ForeignSeed (polyForeign Sid k) m')
    (patch cache : List (Entry k)) (l' : List (ForeignEntry Sid k)) {n n' s : ℕ}
    (hn : (cache ++ patch).length ≤ n) (hn' : l'.length ≤ n')
    (hs : budget.work.eval (gateCap Sid k m m' n n') ≤ s)
    (e : Fin (gateInput Sid (viewParam sid (TableView.ofSeeds k c c' patch cache)
        (foreignRows k l')) +
      gateOutput (viewParam sid (TableView.ofSeeds k c c' patch cache) (foreignRows k l'))) ↪ W)
    (t : CertifiedGate.Device W Ref) {α : Type} (r : α) :
    ProbOracleComp.runWith (closedHandler (W ⊕ Fin s))
      (ProbOracleComp.simulate (wireMap (resolve e))
        ((compile D (viewParam sid (TableView.ofSeeds k c c' patch cache)
          (foreignRows k l'))).issue s >>= fun _ => pure r))
        (zeroExtend t s) =
    pure (r, zeroExtend (t.evolve (place (e.trans Wires.equiv.toEmbedding)
      (xorGate ((encoding (Sid := Sid) k).answerAt sid (TableView.ofSeeds k c c' patch cache).table
        (foreignAnswer k (foreignOverlay l' (TableView.ofSeeds k c c' patch cache).base)))))) s) := by
  rw [TableView.ofSeeds_table, TableView.ofSeeds_base, ← overlay_append]
  exact gate_run D k sid c c' (cache ++ patch) l'
    (gateParam_work budget k sid c c' _ l' hn hn' hs) e t r

end QromOT.BatchOT.Grouped.Lattice.Certified.Gate
