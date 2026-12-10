module

public import EchoOT.BatchOTq.Passive.Oracle.Step5a
public import EchoOT.BatchOTq.Sender.Energy
public import CslibFrontier.Crypto.Protocols.UC.Quantum.QueryCoupling

/-!
# Step 5 of the passive chain: the embedding at the hidden cells removed

`step5P`: the hybrids `h5a` (the table carries `W`, `U` at the hidden cells of the nonce
`n = (r, Δ₀)`) and `h5` (it does not) put probabilities within `2 Qm / √|{Δ // π Δ = 1}|` on every
event, where `Qm` bounds the coherent main-table queries of the program, given `OutOnto P` (every
row of the output map is nonzero). `step5P_exec` is the same with the adversary in front, under the
cost hypothesis of `PassiveCase`.

## Proof

`QMachine.abs_sub_run_withInit_le` with the nonce `n` (audit N7: the nonce is drawn last), modelled
on the sender's step 11 (`Sender/Prog/Step11.lean`), without trigger:

* **The coupling** (`step5Coupled`, the statement `Step5Coupled` of the pilot): along `EmbRel κ`,
  the party port, the adversary's party inputs and the classical network activations do not read
  the main table (`inputP_setT`, `netC_setT`), so they reply alike on both sides, for every `n`,
  and keep the relation (`coupled_sample_map` for the private samples of `netC`); the packet-hash
  gate is the same gate; the main-table gate is the one coupled query, with energy constant `2 √κ`
  (`Sender.mainEnergy_cover`).
* **The initial laws** (`init₀_nonce`): the nonce can be drawn again, last (`sendCoinsS_renonce`,
  `drawAll_renonce`). At the common draws `d` and the nonce `n`, `h5` is the state `eagerOf h5 d`,
  free of `n` (`eagerOf_h5_withN`), and `h5a` is that state with the table
  `embT η ρ ζ ab n W U T₁` (`eagerOf_h5a_withN`), which agrees with `T₁` off
  `hiddenCells … n` (`embP_not_mem`); every address lies in at most `|Row → L|` of these sets
  (`hiddenCover`, which needs `OutOnto P`).
* **The bound**: `Qm · 2 √|Row → L| / √(|Row → L| · |{Δ // π Δ = 1}|) = 2 Qm / √|{Δ // π Δ = 1}|`.

## Main results

* `coupled_sample_map`: a private sample post-processed by two related families of maps is coupled.
* `step5Coupled`: `Step5Coupled encS keyS H κ`, for every `κ`.
* `withN`, `sendCoinsS_renonce`, `drawAll_renonce`, `init₀_nonce`, `eagerOf_h5_withN`,
  `eagerOf_h5a_withN`, `embRel_h5a_h5`.
* `step5P`, `step5P_exec`.
-/

@[expose] public section

namespace EchoOT.BatchOTq.Passive.Oracle

open EchoOT.BatchOT EchoOT.BatchOTq EchoOT.BatchOT.Passive EchoOT.BatchOT.Passive.Proofs
  EchoOT.BatchOT.Passive.Proofs.Oracle Cslib Cslib.Quantum Cslib.Probability
  Cslib.Crypto.Protocols.UC Cslib.Crypto.Protocols.UC.Quantum
open EchoOT.BatchOTq.Receiver.Rows (RowHiding)

local notation "𝒰" => Cslib.Probability.PMF.uniformOfFintype

variable {P : Params} {H : RowHiding P}

/-! ### The coupling -/

section Coupled

/-- **A private sample, post-processed by two families of maps**, is coupled without a query when
the two families of results are related for every outcome. -/
theorem coupled_sample_map {V β γ N : Type} [Fintype N] {c : ℝ} {R : (N → γ) → (N → γ) → Prop}
    {q : ℕ} (p : ProbComp β) (fA fB : N → β → γ) (h : ∀ b, R (fun n => fA n b) (fun n => fB n b)) :
    GatesCoupled c R q (fun n => fA n <$> ProbOracleComp.sample (spec := ClosedPorts V) p)
      (fun n => fB n <$> ProbOracleComp.sample (spec := ClosedPorts V) p) := by
  induction p using OracleComp.induction with
  | pure b => exact .ret _ _ (h b)
  | query_bind k cont ih => exact .sample k _ _ fun i => ih i

/-- Both sides return the same reply at once, from related states. -/
private theorem ret_rel {V ρ' : Type} {c : ℝ} {q κ : ℕ} (s : PSt P) (G : Nonce P → P.Table)
    (D : Nonce P → Finset P.Addr) (hD : ∀ x, (Finset.univ.filter fun n => x ∈ D n).card ≤ κ)
    (hG : ∀ n x, x ∉ D n → G n x = s.e.T x) (r : ρ')
    {YA YB : Nonce P → ProbOracleComp (ClosedPorts V) (ρ' × PSt P)}
    (hA : ∀ n, YA n = pure (r, setT (G n) s)) (hB : ∀ n, YB n = pure (r, s)) :
    GatesCoupled c (HandlerCoupled.Post (EmbRel κ)) q YA YB := by
  obtain rfl : YA = fun n => pure (r, setT (G n) s) := funext hA
  obtain rfl : YB = fun n => pure (r, s) := funext hB
  exact .ret _ _ (Or.inl ⟨⟨r, fun _ => ⟨rfl, rfl⟩⟩, s, G, D, hD, hG, rfl, rfl⟩)

/-- A classical network activation is coupled without a query: it does not read the main table
(`netC_setT`), so both sides make the same private sample, reply alike for every `n`, and keep the
relation. -/
private theorem coupled_net {V : Type} {c : ℝ} {k κ : ℕ} (q : NetQ P) (s : PSt P)
    (G : Nonce P → P.Table) (D : Nonce P → Finset P.Addr)
    (hD : ∀ x, (Finset.univ.filter fun n => x ∈ D n).card ≤ κ)
    (hG : ∀ n x, x ∉ D n → G n x = s.e.T x)
    {YA YB : Nonce P → ProbOracleComp (ClosedPorts V)
      (RoutedNetR (OTOutput P.Output) (NetR P) × PSt P)}
    (hA : ∀ n, YA n = (fun r => ((Sum.inr r.1 : RoutedNetR (OTOutput P.Output) (NetR P)), r.2)) <$>
      ProbOracleComp.sample (netC q (setT (G n) s)))
    (hB : ∀ n, YB n = (fun r => ((Sum.inr r.1 : RoutedNetR (OTOutput P.Output) (NetR P)), r.2)) <$>
      ProbOracleComp.sample (netC q s)) :
    GatesCoupled c (HandlerCoupled.Post (EmbRel κ)) k YA YB := by
  have hs : netC q s = (fun r => (r.1, setT s.e.T r.2)) <$> netC q s := netC_setT q s.e.T s
  have eA : YA = fun n =>
      (fun r => ((Sum.inr r.1 : RoutedNetR (OTOutput P.Output) (NetR P)), setT (G n) r.2)) <$>
        ProbOracleComp.sample (spec := ClosedPorts V) (netC q s) := by
    funext n
    rw [hA, netC_setT, ProbOracleComp.sample_map, Functor.map_map]
  have eB : YB = fun _ =>
      (fun r => ((Sum.inr r.1 : RoutedNetR (OTOutput P.Output) (NetR P)), setT s.e.T r.2)) <$>
        ProbOracleComp.sample (spec := ClosedPorts V) (netC q s) := by
    funext n
    rw [hB]
    conv_lhs => rw [hs]
    rw [ProbOracleComp.sample_map, Functor.map_map]
  rw [eA, eB]
  exact coupled_sample_map (netC q s) _ _ fun r =>
    Or.inl ⟨⟨Sum.inr r.1, fun _ => ⟨rfl, rfl⟩⟩, setT s.e.T r.2, G, D, hD, hG, rfl, rfl⟩

variable [Nonempty P.Table] [Nonempty P.Seed] [Nonempty P.OutSeed]
  [Nonempty {Δ : P.L // P.π Δ = 1}] [Nonempty P.Salt] [Nonempty P.Offset] [Nonempty P.OutSalt]
  (encS : ProbComp P.EncCoins) (keyS : ProbComp P.KeyCoins)

variable (H) in
/-- **The coupling of step 5**: the activations of `POuter₀` are coupled along `EmbRel κ`, with
energy constant `2 √κ` and cost one per coherent main-table query, for every `κ`. -/
theorem step5Coupled (κ : ℕ) : Step5Coupled encS keyS H κ := by
  rintro q sA sB ⟨s, G, D, hD, hG, rfl, rfl⟩
  rcases q with ⟨i, x⟩ | ⟨i, x⟩ | q
  · exact ret_rel (setT s.e.T (inputP i x s).2) G D hD hG (inputP i x s).1
      (fun n => congrArg pure (inputP_setT i x (G n) s))
      (fun _ => congrArg pure (inputP_setT i x s.e.T s))
  · exact ret_rel s G D hD hG (Sum.inl none : RoutedNetR (OTOutput P.Output) (NetR P))
      (fun _ => rfl) (fun _ => rfl)
  · rcases q with i | i | ⟨i, m⟩ | cq
    · exact coupled_net (.deliver i) s G D hD hG (fun _ => rfl) (fun _ => rfl)
    · exact coupled_net (.read i) s G D hD hG (fun _ => rfl) (fun _ => rfl)
    · exact coupled_net (.inject i m) s G D hD hG (fun _ => rfl) (fun _ => rfl)
    · cases cq with
      | mainQuery =>
        exact .query (q := 0) Function.Embedding.inr (fun n => xorGate (mainFun P (G n)))
          (xorGate (mainFun P s.e.T))
          (fun n _ => pure ((Sum.inr none : RoutedNetR (OTOutput P.Output) (NetR P)),
            setT (G n) s))
          (fun _ _ => pure ((Sum.inr none : RoutedNetR (OTOutput P.Output) (NetR P)), s))
          (Sender.mainEnergy_cover s.e.T G D hD hG)
          (ret_rel s G D hD hG _ (fun _ => rfl) (fun _ => rfl))
      | bindQuery =>
        exact .same Function.Embedding.inr (xorGate (bindFun P s.e.Hb))
          (fun n _ => pure ((Sum.inr none : RoutedNetR (OTOutput P.Output) (NetR P)),
            setT (G n) s))
          (fun _ _ => pure ((Sum.inr none : RoutedNetR (OTOutput P.Output) (NetR P)), s))
          (ret_rel s G D hD hG _ (fun _ => rfl) (fun _ => rfl))

end Coupled

/-! ### The initial laws, with the nonce drawn last -/

section Law

/-- The draws `d` with the nonce `n = (r, Δ₀)` of the sender's coins replaced. -/
def withN (d : Draws P H) (n : Nonce P) : Draws P H :=
  { d with sc := { d.sc with r := n.1, Δ₀ := n.2 } }

/-- **`h5` does not depend on the nonce.** -/
theorem eagerOf_h5_withN (d : Draws P H) (n : Nonce P) :
    eagerOf H (PCfg.h5 P) (withN d n) = eagerOf H (PCfg.h5 P) d :=
  rfl

/-- **`h5a` at the nonce `n` is `h5` with the table embedded at the hidden cells of `n`.** -/
theorem eagerOf_h5a_withN (d : Draws P H) (n : Nonce P) :
    eagerOf H (PCfg.h5a P) (withN d n) =
      setT (embT d.sc.η d.ρ d.sc.ζ d.ab n d.W d.U (d.table (PCfg.h5 P)))
        (eagerOf H (PCfg.h5 P) d) := by
  rw [eagerOf_h5a, eagerOf_h5,
    ← hiddenTags_embT d.sc.η d.ρ d.sc.ζ d.ab n d.W d.U (d.table (PCfg.h5 P)) d.W]
  rfl

/-- **The relation of step 5 holds at every common draw**, at cover bound `|Row → L|`. -/
theorem embRel_h5a_h5 (hO : OutOnto P) (d : Draws P H) :
    EmbRel (Fintype.card (P.Row → P.L)) (fun n => eagerOf H (PCfg.h5a P) (withN d n))
      (fun n => eagerOf H (PCfg.h5 P) (withN d n)) :=
  ⟨eagerOf H (PCfg.h5 P) d, fun n => embT d.sc.η d.ρ d.sc.ζ d.ab n d.W d.U (d.table (PCfg.h5 P)),
    fun n => hiddenCells P ((d.table (PCfg.h5 P)).checkExp d.ρ) ((d.table (PCfg.h5 P)).gamma d.ρ)
      d.sc.η d.ρ d.sc.ζ d.ab n,
    hiddenCover P hO _ _ _ _ _ _,
    fun n x hx => embP_not_mem d.sc.η d.ρ d.sc.ζ d.ab n d.W d.U _ _ _ x hx,
    funext fun n => eagerOf_h5a_withN d n, funext fun n => eagerOf_h5_withN d n⟩

variable [Nonempty P.Table] [Nonempty P.Seed] [Nonempty P.OutSeed]
  [Nonempty {Δ : P.L // P.π Δ = 1}] [Nonempty P.Salt] [Nonempty P.Offset] [Nonempty P.OutSalt]
  (encS : ProbComp P.EncCoins) (keyS : ProbComp P.KeyCoins)

omit [Nonempty P.Table] [Nonempty P.Seed] [Nonempty P.OutSeed] in
/-- **The nonce of the sender's coins can be drawn again**: `(r, Δ₀)` is uniform and independent of
the other coins. -/
theorem sendCoinsS_renonce {γ : Type} (k : SendCoins P → PMF γ) :
    (sendCoinsS P encS).eval.bind k =
      (sendCoinsS P encS).eval.bind fun c =>
        (𝒰 (Nonce P)).bind fun n => k { c with r := n.1, Δ₀ := n.2 } := by
  rw [← Cslib.Probability.PMF.uniformOfFintype_prod]
  simp only [sendCoinsS, ProbComp.eval_bind, ProbComp.eval_uniform, ProbComp.eval_pure,
    PMF.bind_bind, PMF.pure_bind, PMF.bind_map, Function.comp_def, PMF.bind_const]
  simp only [PMF.bind_comm (𝒰 (P.Row → P.L))]
  simp only [PMF.bind_comm (𝒰 {Δ : P.L // P.π Δ = 1})]

variable (H)

/-- **The draws with the nonce drawn last**: drawing the coins and then a fresh nonce in place of
`(r, Δ₀)` has the law of the coins. -/
theorem drawAll_renonce :
    (drawAll P encS keyS H).eval =
      (drawAll P encS keyS H).eval.bind fun d => (𝒰 (Nonce P)).map (withN d) := by
  simp only [drawAll, ProbComp.eval_bind, ProbComp.eval_uniform, ProbComp.eval_pure, PMF.bind_bind,
    PMF.pure_bind]
  refine congrArg _ (funext fun T₀ => ?_)
  refine congrArg _ (funext fun Hb => ?_)
  refine congrArg _ (funext fun n => ?_)
  refine congrArg _ (funext fun b => ?_)
  refine congrArg _ (funext fun kc => ?_)
  refine congrArg _ (funext fun K => ?_)
  refine congrArg _ (funext fun ρ => ?_)
  refine congrArg _ (funext fun ab => ?_)
  conv_lhs => rw [sendCoinsS_renonce encS]
  refine congrArg _ (funext fun sc => ?_)
  simp only [PMF.bind_comm (𝒰 (Nonce P))]
  rfl

/-- **The initial law of a hybrid with the nonce drawn last.** -/
theorem init₀_nonce (cfg : PCfg P) :
    (init₀ P encS keyS H cfg).eval = (drawAll P encS keyS H).eval.bind fun d =>
      (𝒰 (Nonce P)).map fun n => eagerOf H cfg (withN d n) := by
  rw [init₀_eval]
  conv_lhs => rw [drawAll_renonce H encS keyS]
  rw [PMF.map_bind]
  refine congrArg _ (funext fun d => ?_)
  rw [PMF.map_comp]
  rfl

/-! ### The step -/

variable {WZ : Type} [Wires WZ] {Ref : Type} [Fintype Ref] [DecidableEq Ref] {α : Type}

/-- **Step 5**: given `OutOnto P`, the hybrids `h5a` and `h5` give every program `Y` on the world
interface, from every state `ρ` of its wires, probabilities within `2 Qm / √|{Δ // π Δ = 1}|` on
every event, where `Qm` bounds the coherent main-table queries of `Y`. -/
theorem step5P (hO : OutOnto P) (Y : ProbOracleComp (QPorts WZ (RLend P) (RSpec P)) α) {Qm : ℕ}
    (hQ : OracleComp.IsCostBounded (portCost (mainCost P)) Y Qm)
    (ρ : DeviceState (Wires.card WZ) Ref Unit) (S : Set α) :
    |(((POuter P encS keyS H (PCfg.h5a P)).run Y ρ).toOuterMeasure S).toReal -
      (((POuter P encS keyS H (PCfg.h5 P)).run Y ρ).toOuterMeasure S).toReal| ≤
      2 * (Qm : ℝ) / √(Fintype.card {Δ : P.L // P.π Δ = 1} : ℝ) := by
  refine (QMachine.abs_sub_run_withInit_le (M := POuter₀ P encS keyS H)
    (step5Coupled H encS keyS (Fintype.card (P.Row → P.L))) (by positivity) Y hQ
    (drawAll P encS keyS H).eval
    (fun d n => eagerOf H (PCfg.h5a P) (withN d n)) (fun d n => eagerOf H (PCfg.h5 P) (withN d n))
    (embRel_h5a_h5 hO) (init₀ P encS keyS H (PCfg.h5a P)) (init₀ P encS keyS H (PCfg.h5 P))
    (init₀_nonce H encS keyS _) (init₀_nonce H encS keyS _) ρ S).trans (le_of_eq ?_)
  have hN : (Fintype.card (Nonce P) : ℝ) =
      (Fintype.card (P.Row → P.L) : ℝ) * (Fintype.card {Δ : P.L // P.π Δ = 1} : ℝ) := by
    exact_mod_cast Fintype.card_prod (P.Row → P.L) {Δ : P.L // P.π Δ = 1}
  have hκ : 0 < √(Fintype.card (P.Row → P.L) : ℝ) :=
    Real.sqrt_pos.mpr (by exact_mod_cast Fintype.card_pos)
  have hO' : 0 < √(Fintype.card {Δ : P.L // P.π Δ = 1} : ℝ) :=
    Real.sqrt_pos.mpr (by exact_mod_cast Fintype.card_pos)
  rw [hN, Real.sqrt_mul (Nat.cast_nonneg _)]
  field_simp

/-- **Step 5, with the adversary in front**, under the cost hypothesis of `PassiveCase`. -/
theorem step5P_exec (hO : OutOnto P) {AdvQ AdvR : Type} {LAdv : ℕ → AdvQ → Type}
    (A : QExecAdversary 2 (BatchInput P) (OTOutput P.Output) (NetQ P) (NetR P) AdvQ AdvR
      (fun _ => LP P) (fun _ => LN P) LAdv) (κ : ℕ)
    {β : Type} (Z : ProbOracleComp (QPorts WZ (Sum.elim (LP P) (LAdv κ))
      (execSpec 2 (BatchInput P) (OTOutput P.Output) AdvQ AdvR)) β) {Qm : ℕ}
    (hQ : OracleComp.IsCostBounded (portCost (mainCost P))
      ((((A κ ∅).liftRight (LP P) (partySpec 2 (BatchInput P) (OTOutput P.Output))).host
        WZ).link Z) Qm)
    (ρ : DeviceState (Wires.card WZ) Ref Unit) (S : Set β) :
    |(((((A κ ∅).liftRight (LP P) (partySpec 2 (BatchInput P) (OTOutput P.Output))).comp
        (POuter P encS keyS H (PCfg.h5a P))).run Z ρ).toOuterMeasure S).toReal -
      (((((A κ ∅).liftRight (LP P) (partySpec 2 (BatchInput P) (OTOutput P.Output))).comp
        (POuter P encS keyS H (PCfg.h5 P))).run Z ρ).toOuterMeasure S).toReal| ≤
      2 * (Qm : ℝ) / √(Fintype.card {Δ : P.L // P.π Δ = 1} : ℝ) := by
  rw [QMachine.run_comp
      ((A κ ∅).liftRight (LP P) (partySpec 2 (BatchInput P) (OTOutput P.Output)))
      (POuter P encS keyS H (PCfg.h5a P)) Z ρ,
    QMachine.run_comp ((A κ ∅).liftRight (LP P) (partySpec 2 (BatchInput P) (OTOutput P.Output)))
      (POuter P encS keyS H (PCfg.h5 P)) Z ρ]
  exact step5P H encS keyS hO _ hQ _ S

end Law

end EchoOT.BatchOTq.Passive.Oracle
