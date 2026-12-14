module

public import QromOT.Security.Sender.Outer
public import QromOT.Security.Sender.Energy
public import QromOT.Security.Receiver.Statement
public import QromOT.Algebra.Sender.Proofs.FirstFlight
public import CslibFrontier.Crypto.Protocols.UC.Quantum.QueryCoupling

/-!
# Step 11 of the corrupt-sender chain: the cells programmed at the flight-1 activation

`step11S`: hybrids 10 and 11 over the plain packet hash, `(SOuter P keyS scfg HybCfg.h10).comp
(hashTable P)` and `(SOuter P keyS scfg HybCfg.h11).comp (hashTable P)`, put probabilities within
`2 Qm √(firstCover P) / √|FirstNonce P|` on every event, where `Qm` bounds the coherent main-table
queries of the program. `step11S_exec` is the same with the adversary in front, under the cost
hypothesis of `SenderCase`.

## Proof

`QMachine.abs_sub_run_withInit_le` with the flight-1 nonce `n` as the nonce, for every pair of
configurations that differ only in `prog` (`step11_pair`): side A (`prog = init`) starts with the
cells of `n` programmed into the table `T`, side B (`prog = boundary`) with `T` and the
programming pending.

* **The relation** `ProgRel`: one core `c` before flight 1 with the programming pending, on side A
  as `progA c n` (cells programmed, nothing pending), on side B as `progB c n` (pending), and one
  packet hash.
* **The coupling** (`progCoupled`): before flight 1 the classical activations do not read the
  table, the nonce, or the pending flag, and reply alike (`.ret`); the packet-hash gate is the same
  (`.same`); the main-table gate is the one coupled query, with energy constant
  `2 √(firstCover P)` (`mainEnergy_first`); the flight-1 activation (`deliver 1`) programs the
  cells on side B and makes the two sides equal.
* **The initial laws** (`sflat_init_nonce`): the nonce is drawn last, after the other coins of
  `drawAll` and the packet hash.
-/

@[expose] public section

namespace QromOT.BatchOTq.Sender.Prog

open QromOT.BatchOT QromOT.BatchOTq QromOT.BatchOT.CorruptSender Cslib Cslib.Quantum
  Cslib.Crypto.Protocols.UC Cslib.Crypto.Protocols.UC.Quantum

variable {P : Params}

/-! ### The relation -/

/-- Side A at the nonce `n`: the cells of `n` programmed into the table, nothing pending. -/
def progA (c : Core P) (n : FirstNonce P) : Core P :=
  { c with
    n := n
    T := programFirst c.T (firstFlight n) (firstPads n) (keysOf c.T c.b c.k c.K)
    prog := false }

/-- Side B at the nonce `n`: the programming pending. -/
def progB (c : Core P) (n : FirstNonce P) : Core P :=
  { c with n := n }

/-- **The relation of step 11**: one core `c` before flight 1 with the programming pending, at the
nonce `n` as `progA c n` on side A and as `progB c n` on side B, and one packet hash. -/
def ProgRel (a b : FirstNonce P → Core P × P.BindTable) : Prop :=
  ∃ (c : Core P) (Hb : P.BindTable), c.phase = .start ∧ c.prog = true ∧
    a = (fun n => (progA c n, Hb)) ∧ b = (fun n => (progB c n, Hb))

/-! ### The coupling -/

section Coupled

/-- Both sides return the same reply at once, from related states. -/
private theorem ret_rel {ρ' V : Type} {C : ℝ} {q : ℕ} (c : Core P) (Hb : P.BindTable)
    (hph : c.phase = .start) (hpr : c.prog = true) (r : ρ')
    {YA YB : FirstNonce P → ProbOracleComp (ClosedPorts V) (ρ' × (Core P × P.BindTable))}
    (hA : ∀ n, YA n = pure (r, (progA c n, Hb))) (hB : ∀ n, YB n = pure (r, (progB c n, Hb))) :
    GatesCoupled C (HandlerCoupled.Post ProgRel) q YA YB := by
  obtain rfl : YA = fun n => pure (r, (progA c n, Hb)) := funext hA
  obtain rfl : YB = fun n => pure (r, (progB c n, Hb)) := funext hB
  exact .ret _ _ (Or.inl ⟨⟨r, fun _ => ⟨rfl, rfl⟩⟩, c, Hb, hph, hpr, rfl, rfl⟩)

/-- Both sides return the same values at once. -/
private theorem ret_eq {α V : Type} {C : ℝ} {q : ℕ} (a : FirstNonce P → α × (Core P × P.BindTable))
    {YA YB : FirstNonce P → ProbOracleComp (ClosedPorts V) (α × (Core P × P.BindTable))}
    (hA : ∀ n, YA n = pure (a n)) (hB : ∀ n, YB n = pure (a n)) :
    GatesCoupled C (HandlerCoupled.Post ProgRel) q YA YB := by
  obtain rfl : YA = fun n => pure (a n) := funext hA
  obtain rfl : YB = fun n => pure (a n) := funext hB
  exact .ret _ _ (Or.inr rfl)

variable [Nonempty P.Table] [Nonempty P.Seed] [Nonempty P.OutSeed] (keyS : ProbComp P.KeyCoins)
  (scfg : SimConfig P)

/-- **The activations of step 11 are coupled** along `ProgRel`, with energy constant
`2 √(firstCover P)` and cost `1` per coherent main-table query, for every configuration. -/
theorem progCoupled (hcov : FirstCellsCover P) (kn : Knobs) (cfg : HybCfg) :
    (SFlat P keyS scfg kn cfg).HandlerCoupled (2 * √(firstCover P : ℝ)) ProgRel (mainCost P) := by
  rintro q a b ⟨c, Hb, hph, hpr, rfl, rfl⟩
  have hR : ProgRel (fun n => (progA c n, Hb)) (fun n => (progB c n, Hb)) :=
    ⟨c, Hb, hph, hpr, rfl, rfl⟩
  rcases q with ⟨i, x⟩ | x | q
  · obtain ⟨T, pr, vS, n₀, b, k, K, ρ, ab, σ, ph, out, sOut, cut, dec, mark, fl₁, fl₂, fin⟩ := c
    obtain rfl : ph = .start := hph
    obtain rfl : pr = true := hpr
    let c₀ : Core P := ⟨T, true, vS, n₀, b, k, K, ρ, ab, σ, .start, out, sOut, cut, dec, mark, fl₁,
      fl₂, fin⟩
    rcases fin_two_cases i with rfl | rfl
    · exact ret_rel c₀ Hb rfl rfl (none : Option (OTOutput P.Output)) (fun _ => rfl) (fun _ => rfl)
    · cases x with
      | choose σ' =>
        cases σ with
        | none =>
          exact ret_rel { c₀ with σ := some σ' } Hb rfl rfl (none : Option (OTOutput P.Output))
            (fun _ => rfl) (fun _ => rfl)
        | some σ₀ =>
          exact ret_rel { c₀ with σ := some σ₀ } Hb rfl rfl (none : Option (OTOutput P.Output))
            (fun _ => rfl) (fun _ => rfl)
      | query =>
        exact ret_rel c₀ Hb rfl rfl (none : Option (OTOutput P.Output)) (fun _ => rfl)
          (fun _ => rfl)
      | send _ =>
        exact ret_rel c₀ Hb rfl rfl (none : Option (OTOutput P.Output)) (fun _ => rfl)
          (fun _ => rfl)
  · exact ret_rel c Hb hph hpr (Sum.inl none : RoutedNetR (OTOutput P.Output) (NetR P))
      (fun _ => rfl) (fun _ => rfl)
  · cases q with
    | ro cq =>
      cases cq with
      | mainQuery =>
        exact .query (q := 0) Function.Embedding.inr
          (fun n => xorGate (mainFun P (progA c n).T)) (xorGate (mainFun P c.T))
          (fun n _ => pure ((Sum.inr none : RoutedNetR (OTOutput P.Output) (NetR P)),
            (progA c n, Hb)))
          (fun n _ => pure ((Sum.inr none : RoutedNetR (OTOutput P.Output) (NetR P)),
            (progB c n, Hb)))
          (mainEnergy_first hcov c.T fun _ => keysOf c.T c.b c.k c.K)
          (.ret _ _ (Or.inl ⟨⟨.inr none, fun _ => ⟨rfl, rfl⟩⟩, hR⟩))
      | bindQuery =>
        exact .same Function.Embedding.inr (xorGate (bindFun P Hb))
          (fun n _ => pure ((Sum.inr none : RoutedNetR (OTOutput P.Output) (NetR P)),
            (progA c n, Hb)))
          (fun n _ => pure ((Sum.inr none : RoutedNetR (OTOutput P.Output) (NetR P)),
            (progB c n, Hb)))
          (.ret _ _ (Or.inl ⟨⟨.inr none, fun _ => ⟨rfl, rfl⟩⟩, hR⟩))
    | deliver i =>
      obtain ⟨T, pr, vS, n₀, b, k, K, ρ, ab, σ, ph, out, sOut, cut, dec, mark, fl₁, fl₂, fin⟩ := c
      obtain rfl : ph = .start := hph
      obtain rfl : pr = true := hpr
      let c₀ : Core P := ⟨T, true, vS, n₀, b, k, K, ρ, ab, σ, .start, out, sOut, cut, dec, mark,
        fl₁, fl₂, fin⟩
      rcases fin_two_cases i with rfl | rfl
      · exact ret_rel c₀ Hb rfl rfl (Sum.inr none : RoutedNetR (OTOutput P.Output) (NetR P))
          (fun _ => rfl) (fun _ => rfl)
      · exact ret_eq (fun n => ((Sum.inr (front1 (progB c₀ n)).1 :
            RoutedNetR (OTOutput P.Output) (NetR P)), ((front1 (progB c₀ n)).2, Hb)))
          (fun _ => rfl) (fun _ => rfl)
    | read i =>
      exact ret_rel c Hb hph hpr ((Sum.inr (if i = 0 then c.sOut else c.out) :
          RoutedNetR (OTOutput P.Output) (NetR P))) (fun _ => rfl) (fun _ => rfl)
    | inject i m =>
      obtain ⟨T, pr, vS, n₀, b, k, K, ρ, ab, σ, ph, out, sOut, cut, dec, mark, fl₁, fl₂, fin⟩ := c
      obtain rfl : ph = .start := hph
      obtain rfl : pr = true := hpr
      let c₀ : Core P := ⟨T, true, vS, n₀, b, k, K, ρ, ab, σ, .start, out, sOut, cut, dec, mark,
        fl₁, fl₂, fin⟩
      rcases fin_two_cases i with rfl | rfl
      · exact ret_rel { c₀ with sOut := some m } Hb rfl rfl
          (Sum.inr none : RoutedNetR (OTOutput P.Output) (NetR P)) (fun _ => rfl) (fun _ => rfl)
      · exact ret_rel c₀ Hb rfl rfl (Sum.inr none : RoutedNetR (OTOutput P.Output) (NetR P))
          (fun _ => rfl) (fun _ => rfl)

end Coupled

/-! ### The initial laws -/

section Law

local notation "𝒰" => Cslib.Probability.PMF.uniformOfFintype

variable [Nonempty P.Table] [Nonempty P.Seed] [Nonempty P.OutSeed] (keyS : ProbComp P.KeyCoins)
  (scfg : SimConfig P)

/-- The law of the packet hash and the coins of `drawAll`; the nonce among them is not used. -/
noncomputable def lawX : PMF (P.BindTable × Draws P) :=
  (𝒰 P.BindTable).bind fun Hb => (drawAll P keyS).eval.map fun d => (Hb, d)

/-- **The initial law of the flat hybrid with the nonce drawn last**: the packet hash and the
other coins, then a uniform flight-1 nonce. -/
theorem sflat_init_nonce (kn : Knobs) (cfg : HybCfg) :
    (SFlat P keyS scfg kn cfg).init.eval = (lawX keyS).bind fun x =>
      (𝒰 (FirstNonce P)).map fun n => (coreOf cfg { x.2 with n := n }, x.1) := by
  simp only [SFlat, initCore, lawX, drawAll, ProbComp.eval_bind, ProbComp.eval_pure,
    ProbComp.eval_uniform, ProbComp.eval_map, PMF.map_bind, PMF.pure_map, PMF.bind_bind,
    PMF.pure_bind, PMF.bind_const]
  refine congrArg _ (funext fun Hb => ?_)
  refine congrArg _ (funext fun T₀ => ?_)
  refine congrArg _ (funext fun v => ?_)
  rw [PMF.bind_comm]
  refine congrArg _ (funext fun b => ?_)
  rw [PMF.bind_comm]
  refine congrArg _ (funext fun k => ?_)
  rw [PMF.bind_comm]
  refine congrArg _ (funext fun K => ?_)
  rw [PMF.bind_comm]
  refine congrArg _ (funext fun ρ => ?_)
  rw [PMF.bind_comm]
  refine congrArg _ (funext fun ab => ?_)
  rfl

omit [Nonempty P.Table] [Nonempty P.Seed] [Nonempty P.OutSeed] in
/-- On a configuration with `prog = init`, the initial core at the nonce `n` is `progA` of the
initial core of the configuration with `prog = boundary`. -/
theorem coreOf_init (cfg : HybCfg) (hcfg : cfg.prog = .init) (d : Draws P) (n : FirstNonce P) :
    coreOf cfg { d with n := n } = progA (coreOf { cfg with prog := .boundary } d) n := by
  obtain ⟨pr, refresh, opp, vLazy, bLazy, back, consistent⟩ := cfg
  obtain rfl : pr = .init := hcfg
  rfl

/-! ### The step -/

variable {WZ : Type} [Wires WZ] {Ref : Type} [Fintype Ref] [DecidableEq Ref] {α : Type}

/-- **Step 11 for a pair of configurations** that differ only in `prog`: the cells programmed at
`init` and at the flight-1 activation give every program `Y` on the world interface, from every
state `ρ` of its wires, probabilities within `2 Qm √(firstCover P) / √|FirstNonce P|` on every
event, where `Qm` bounds the coherent main-table queries of `Y`. -/
theorem step11_pair (hcov : FirstCellsCover P) (kn : Knobs) (cfg : HybCfg)
    (hcfg : cfg.prog = .init) (Y : ProbOracleComp (QPorts WZ (RLend P) (RSpec P)) α) {Qm : ℕ}
    (hQ : OracleComp.IsCostBounded (portCost (mainCost P)) Y Qm)
    (ρ : DeviceState (Wires.card WZ) Ref Unit) (S : Set α) :
    |(((SFlat P keyS scfg kn cfg).run Y ρ).toOuterMeasure S).toReal -
      (((SFlat P keyS scfg kn { cfg with prog := .boundary }).run Y ρ).toOuterMeasure S).toReal| ≤
      2 * Qm * √(firstCover P : ℝ) / √(Fintype.card (FirstNonce P)) := by
  have hA : (SFlat P keyS scfg kn cfg).init.eval = (lawX keyS).bind fun x =>
      (𝒰 (FirstNonce P)).map fun n =>
        (progA (coreOf { cfg with prog := .boundary } x.2) n, x.1) := by
    rw [sflat_init_nonce]
    refine congrArg _ (funext fun x => congrArg (PMF.map · _) (funext fun n => ?_))
    rw [coreOf_init cfg hcfg]
  have hB : (SFlat P keyS scfg kn { cfg with prog := .boundary }).init.eval =
      (lawX keyS).bind fun x => (𝒰 (FirstNonce P)).map fun n =>
        (progB (coreOf { cfg with prog := .boundary } x.2) n, x.1) :=
    sflat_init_nonce keyS scfg kn _
  refine (QMachine.abs_sub_run_withInit_le (M := SFlat P keyS scfg kn cfg)
    (progCoupled keyS scfg hcov kn cfg) (by positivity) Y hQ (lawX keyS)
    (fun x n => (progA (coreOf { cfg with prog := .boundary } x.2) n, x.1))
    (fun x n => (progB (coreOf { cfg with prog := .boundary } x.2) n, x.1))
    (fun x => ⟨coreOf { cfg with prog := .boundary } x.2, x.1, rfl, rfl, rfl, rfl⟩)
    (SFlat P keyS scfg kn cfg).init (SFlat P keyS scfg kn { cfg with prog := .boundary }).init
    hA hB ρ S).trans (le_of_eq ?_)
  ring

/-- **Step 11**: hybrids 10 and 11 over the plain packet hash give every program `Y` on the world
interface probabilities within `2 Qm √(firstCover P) / √|FirstNonce P|` on every event, where `Qm`
bounds the coherent main-table queries of `Y`. -/
theorem step11S (Y : ProbOracleComp (QPorts WZ (RLend P) (RSpec P)) α) {Qm : ℕ}
    (hQ : OracleComp.IsCostBounded (portCost (mainCost P)) Y Qm)
    (ρ : DeviceState (Wires.card WZ) Ref Unit) (S : Set α) :
    |((((SOuter P keyS scfg HybCfg.h10).comp (hashTable P)).run Y ρ).toOuterMeasure S).toReal -
      ((((SOuter P keyS scfg HybCfg.h11).comp (hashTable P)).run Y ρ).toOuterMeasure S).toReal| ≤
      2 * Qm * √(firstCover P : ℝ) / √(Fintype.card (FirstNonce P)) := by
  rw [SOuter_comp_hashTable_run, SOuter_comp_hashTable_run]
  exact step11_pair keyS scfg (CorruptSender.Proofs.firstCover P) HybCfg.h10.knobs HybCfg.h10 rfl
    Y hQ ρ S

/-- **Step 11, with the adversary in front**, under the cost hypothesis of `SenderCase`. -/
theorem step11S_exec {AdvQ AdvR : Type} {LAdv : ℕ → AdvQ → Type}
    (A : QExecAdversary 2 (BatchInput P) (OTOutput P.Output) (NetQ P) (NetR P) AdvQ AdvR
      (fun _ => LP P) (fun _ => LN P) LAdv) (κ : ℕ)
    {β : Type} (Z : ProbOracleComp (QPorts WZ (Sum.elim (LP P) (LAdv κ))
      (execSpec 2 (BatchInput P) (OTOutput P.Output) AdvQ AdvR)) β) {Qm : ℕ}
    (hQ : OracleComp.IsCostBounded (portCost (mainCost P))
      ((((A κ {0}).liftRight (LP P) (partySpec 2 (BatchInput P) (OTOutput P.Output))).host
        WZ).link Z) Qm)
    (ρ : DeviceState (Wires.card WZ) Ref Unit) (S : Set β) :
    |(((((A κ {0}).liftRight (LP P) (partySpec 2 (BatchInput P) (OTOutput P.Output))).comp
        ((SOuter P keyS scfg HybCfg.h10).comp (hashTable P))).run Z ρ).toOuterMeasure S).toReal -
      (((((A κ {0}).liftRight (LP P) (partySpec 2 (BatchInput P) (OTOutput P.Output))).comp
        ((SOuter P keyS scfg HybCfg.h11).comp (hashTable P))).run Z ρ).toOuterMeasure S).toReal| ≤
      2 * Qm * √(firstCover P : ℝ) / √(Fintype.card (FirstNonce P)) := by
  rw [QMachine.run_comp
      ((A κ {0}).liftRight (LP P) (partySpec 2 (BatchInput P) (OTOutput P.Output)))
      ((SOuter P keyS scfg HybCfg.h10).comp (hashTable P)) Z ρ,
    QMachine.run_comp ((A κ {0}).liftRight (LP P) (partySpec 2 (BatchInput P) (OTOutput P.Output)))
      ((SOuter P keyS scfg HybCfg.h11).comp (hashTable P)) Z ρ]
  exact step11S keyS scfg _ hQ _ S

end Law

end QromOT.BatchOTq.Sender.Prog
