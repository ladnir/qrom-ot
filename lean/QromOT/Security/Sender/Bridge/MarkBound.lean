/-
Copyright (c) 2026 Peter Rindal. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Peter Rindal
-/

module

public import QromOT.Security.Sender.Bridge.Erase
public import QromOT.Security.Sender.Inv.Cost
public import CslibFrontier.Crypto.Protocols.UC.Machine.Execution
public import CslibFrontier.Crypto.Protocols.UC.Quantum.Invariant
public import QromOT.Security.Sender.Bridge.ReplySupport
import CslibFrontier.Crypto.Game.Order
import CslibFrontier.Probability.PMF.Bool

/-!
# The ghost `mark` in the full composite: `Pr[mark] ≤ ε₂` (steps 5 and 8)

Steps 5 and 8 of the corrupt-sender chain are bounded by the probability that the ghost `mark` of
the core is raised in the **full** composite, where the outer machine receives the extracted
packet:

    (SFix P keyS scfg kn cfg).comp (hashOf (extractableHash P)).

`mark` is raised at the decision when the read digest `y` equals the cut's digest `h` at an
opening other than the extracted packet `e`. The oracle's bookkeeping raises `bad` at the same
read: its cut is `(h, e)` (set by the one extraction, at flight 3), the read value is `h`, and the
read address is not `e`. So `mark → bad` holds on every reachable state (`reach_markInv`), and
`Pr[mark] ≤ Pr[bad] ≤ ε₂ = extractErr₂ P.wb (Qb + 1) 1` by E2 for the full composite
(`succProbability_hashBook_bad_le_full`) and the budgets of `SFix` (`SFix_link_cost_bind`,
`SFix_link_cost_read`).

The invariant `MarkInv` relates the core and the oracle's `Book`: `SInv` of the core; no cut before
flight 3; the core's cut record is the oracle's cut, with the digest read as a string; and
`mark → bad`. It is kept along the possible results of every activation of `coreHandle` run
against the oracle placed below (`MarkInv.step`): a quiet activation leaves the `Book` and the
fields of the invariant alone, flight 3 sets both cuts with the same extracted packet, and the
decision's read raises `bad` exactly where the decision raises `mark`.

## Main definitions

* `MarkInv`: the joint invariant of the core and the oracle's bookkeeping.

## Main results

* `MarkInv.step`, `reach_markInv`: the invariant on the reachable states of the full composite.
* `succProbability_mark_le`: **`Pr[mark] ≤ extractErr₂ P.wb (Qb + 1) 1`** in the full composite.
* `succProbability_mark_le_cfg`: the same at `kn = cfg.knobs`.

The erase hypothesis is discharged for `consistent = false` in `Sender/Bridge/MarkGhost.lean`
(`succProbability_mark_le_ghost`, and the instances at `h3` and `h8`).
-/

@[expose] public section

namespace QromOT.BatchOTq.Sender.Bridge

open QromOT.BatchOT QromOT.BatchOTq QromOT.BatchOTq.Sender QromOT.BatchOT.CorruptSender
  QromOT.BatchOT.CorruptSender.Proofs Cslib Cslib.Quantum Cslib.Crypto.Protocols.UC
  Cslib.Crypto.Protocols.UC.Quantum Cslib.Crypto.Protocols.UC.Quantum.Extraction Cslib.Crypto
  QromOT.BatchOTq.Sender.Inv

attribute [local instance] packetOrder

variable {P : Params}

/-! ### The packet hash placed below a caller -/

section Below

/-- A query of the packet hash leaves the bookkeeping. -/
theorem mem_support_hashOf_query (b : Book P.Packet P.wb) {u : Unit × Book P.Packet P.wb}
    (hu : u ∈ OracleComp.support (((hashOf (extractableHash P)).handle .query).run b)) :
    u.2 = b := by
  obtain ⟨x, hx, rfl⟩ := OracleComp.mem_supportWith_map_iff.mp hu
  exact mem_support_queryAct _ b hx

/-- A read of the packet hash at `p` replying `v` records the read of `p` with the value
`bitVecEquiv P.wb v`. -/
theorem mem_support_hashOf_read (p : P.Packet) (b : Book P.Packet P.wb)
    {u : BitVec P.wb × Book P.Packet P.wb}
    (hu : u ∈ OracleComp.support (((hashOf (extractableHash P)).handle (.read p)).run b)) :
    u.2 = b.read p (bitVecEquiv P.wb u.1) := by
  obtain ⟨x, hx, rfl⟩ := OracleComp.mem_supportWith_map_iff.mp hu
  have hx' := mem_support_readAct p b hx
  change x.2 = b.read p (bitVecEquiv P.wb ((bitVecEquiv P.wb).symm x.1))
  rw [Equiv.apply_symm_apply]
  convert hx' using 2

/-- `extract t` of the packet hash replying `ξ` records the cut at the string of `t` with `ξ`. -/
theorem mem_support_hashOf_extract (t : BitVec P.wb) (b : Book P.Packet P.wb)
    {u : Option P.Packet × Book P.Packet P.wb}
    (hu : u ∈ OracleComp.support (((hashOf (extractableHash P)).handle (.extract t)).run b)) :
    u.2 = b.extract (bitVecEquiv P.wb t) u.1 := by
  obtain ⟨x, hx, rfl⟩ := OracleComp.mem_supportWith_map_iff.mp hu
  exact mem_support_extractableOracle_extract _ _ b hx

variable (OA : Type) {L V : Type} (ρ : (OA ⊕ ExtractWires P.Packet P.wb) ⊕ L ↪ V)

/-- The empty hash call returns its dummy answer and leaves the bookkeeping. -/
theorem mem_support_callH_idle (b : Book P.Packet P.wb) {z : HAns P × Book P.Packet P.wb}
    (hz : z ∈ OracleComp.support (((hashOf (extractableHash P)).below OA ρ).runFrom
      (callH (V := OA ⊕ L) .idle) b)) :
    z = ((none, 0), b) :=
  (Machine.mem_support_runFrom_pure _).mp hz

/-- The extraction at `t`, answered by the packet hash below: the answer `(ξ, 0)` and the cut at
the string of `t` with `ξ`. -/
theorem mem_support_callH_extract (t : BitVec P.wb) (b : Book P.Packet P.wb)
    {z : HAns P × Book P.Packet P.wb}
    (hz : z ∈ OracleComp.support (((hashOf (extractableHash P)).below OA ρ).runFrom
      (callH (V := OA ⊕ L) (.extract t)) b)) :
    ∃ ξ, z = ((ξ, 0), b.extract (bitVecEquiv P.wb t) ξ) := by
  simp only [callH] at hz
  erw [Machine.runFrom_map] at hz
  obtain ⟨u, hu, rfl⟩ := OracleComp.mem_supportWith_map_iff.mp hz
  have hu' := mem_support_hashOf_extract t b
    ((hashOf (extractableHash P)).mem_support_below_query_inr OA ρ (HashQ.extract t) _ b hu)
  exact ⟨u.1, by rw [← hu']; rfl⟩

/-- The read at `p`, answered by the packet hash below: the answer `(none, v)` and the read of
`p` recorded with the value `bitVecEquiv P.wb v`. -/
theorem mem_support_callH_read (p : P.Packet) (b : Book P.Packet P.wb)
    {z : HAns P × Book P.Packet P.wb}
    (hz : z ∈ OracleComp.support (((hashOf (extractableHash P)).below OA ρ).runFrom
      (callH (V := OA ⊕ L) (.read p)) b)) :
    ∃ v, z = ((none, v), b.read p (bitVecEquiv P.wb v)) := by
  simp only [callH] at hz
  erw [Machine.runFrom_map] at hz
  obtain ⟨u, hu, rfl⟩ := OracleComp.mem_supportWith_map_iff.mp hz
  have hu' := mem_support_hashOf_read p b
    ((hashOf (extractableHash P)).mem_support_below_query_inr OA ρ (HashQ.read p) _ b hu)
  exact ⟨u.1, by rw [← hu']; rfl⟩

end Below

/-- **An activation of the shape of `netAct`**, against any machine: the hash call, a sample, and
the reply; every result carries the state after the hash call. -/
theorem mem_support_runFrom_shape {ιI : Type} {I : ιI → Type} {V ρ' : Type}
    (M : Machine I (HashPorts P V)) (call : HCall P) (F : HAns P → ProbComp (NetR P × Core P))
    (w : NetR P → ρ') (s : M.State) {y : (ρ' × Core P) × M.State}
    (hy : y ∈ OracleComp.support (M.runFrom (callH call >>= fun a =>
      ProbOracleComp.sample (F a) >>= fun r => pure (w r.1, r.2)) s)) :
    ∃ z ∈ OracleComp.support (M.runFrom (callH call) s),
      ∃ r ∈ OracleComp.support (F z.1), y = ((w r.1, r.2), z.2) := by
  obtain ⟨z, hz, hy⟩ := (Machine.mem_support_runFrom_bind M).mp hy
  obtain ⟨u, hu, hy⟩ := (Machine.mem_support_runFrom_bind M).mp hy
  obtain ⟨hu1, hu2⟩ := (Machine.mem_support_runFrom_sample M _ _).mp hu
  refine ⟨z, hz, u.1, hu1, ?_⟩
  rw [(Machine.mem_support_runFrom_pure M).mp hy, hu2]

/-! ### The joint invariant -/

/-- **The joint invariant of the full composite**, on the core and the oracle's bookkeeping: `SInv`
of the core; no cut before flight 3; the core's cut record is the oracle's cut, with the digest
read as a string; and `mark → bad`. -/
structure MarkInv (s : Core P × Book P.Packet P.wb) : Prop where
  /-- The invariant of the reachable cores. -/
  sinv : SInv s.1
  /-- No cut before flight 3. -/
  cut_pre : s.1.phase = .start ∨ s.1.phase = .wait2 → s.1.cut = none
  /-- No cut in the core, no cut in the oracle. -/
  cut_none : s.1.cut = none → s.2.cut = none
  /-- The core's cut record `(h, e)` is the oracle's cut `(bitVecEquiv P.wb h, e)`. -/
  cut_some : ∀ h e, s.1.cut = some (h, e) → s.2.cut = some (bitVecEquiv P.wb h, e)
  /-- The ghost `mark` implies the oracle's `bad`. -/
  mark : s.1.mark = true → s.2.bad = true

/-- The invariant at the initial states: the initial cores and the empty bookkeeping. -/
theorem markInv_init [Nonempty P.Table] [Nonempty P.Seed] [Nonempty P.OutSeed] (cfg : HybCfg)
    (d : Draws P) : MarkInv (coreOf cfg d, Book.init) where
  sinv := coreOf_SInv cfg d
  cut_pre _ := rfl
  cut_none _ := rfl
  cut_some _ _ hc := by cases hc
  mark hm := by cases hm

/-- **A quiet step** keeps the invariant, with the bookkeeping unchanged. -/
theorem MarkInv.quiet {c c' : Core P} {b : Book P.Packet P.wb} (hJ : MarkInv (c, b))
    (hq : Quiet c c') : MarkInv (c', b) := by
  rcases hq with ⟨σ, s, rfl⟩ | ⟨hph, rfl⟩ | ⟨c₀, lab, o, ⟨σ, s, rfl⟩, hph, rfl⟩
  · exact ⟨hJ.sinv.calm ⟨σ, s, rfl⟩, hJ.cut_pre, hJ.cut_none, hJ.cut_some, hJ.mark⟩
  · exact ⟨hJ.sinv.quiet (Or.inr (Or.inl ⟨hph, rfl⟩)), fun _ => hJ.cut_pre (Or.inl hph),
      hJ.cut_none, hJ.cut_some, hJ.mark⟩
  · refine ⟨hJ.sinv.quiet (Or.inr (Or.inr ⟨_, lab, o, ⟨σ, s, rfl⟩, hph, rfl⟩)), ?_, hJ.cut_none,
      hJ.cut_some, hJ.mark⟩
    rintro (hp | hp) <;> cases hp

/-- **Flight 3** keeps the invariant: the core's cut record and the oracle's cut are set by the same
extraction, at the digest `h` and with the extracted `e`. -/
theorem MarkInv.front3 {c c₀ : Core P} {b : Book P.Packet P.wb} (hJ : MarkInv (c, b))
    (hc : Calm c c₀) {h : P.Flight2} (hph : c.phase = .wait2) (e : Option P.Packet)
    (v : Option P.Table) : MarkInv (front3Post c₀ h e v, b.extract (bitVecEquiv P.wb h) e) := by
  have hb : b.cut = none := hJ.cut_none (hJ.cut_pre (Or.inr hph))
  obtain ⟨σ, s, rfl⟩ := hc
  refine ⟨hJ.sinv.step (Or.inr (Or.inl ⟨_, h, e, v, ⟨σ, s, rfl⟩, hph, rfl⟩)), ?_, ?_, ?_, ?_⟩
  · rintro (hp | hp) <;> cases hp
  · intro hc'
    cases hc'
  · intro h' e' hc'
    have hc'' : some (h, e) = some (h', e') := hc'
    obtain ⟨rfl, rfl⟩ : h = h' ∧ e = e' := by simpa using hc''
    obtain ⟨cut, log, bad⟩ := b
    change cut = none at hb
    subst hb
    rfl
  · intro hm
    exact Book.bad_extract (hJ.mark hm) _ _

/-- **The decision** keeps the invariant: its read leaves the cut, and raises `bad` where the
decision raises `mark` (the read value is the cut's digest at an opening other than the extracted
packet). -/
theorem MarkInv.decision {c c₀ : Core P} {b : Book P.Packet P.wb} (hJ : MarkInv (c, b))
    (hc : Calm c c₀) {h : P.Flight2} (hph : c.phase = .wait4 h) (f4 : P.Flight4)
    (y : BitVec P.wb) (bb : P.Row → ZMod 2) (ab : P.OutSeed) (ph : RPhase P)
    (o : Option (Flight P)) (fi : Option (SimFin P)) (hp : isPre ph = false) :
    MarkInv ({ decCore c₀ h f4 y bb ab with phase := ph, out := o, fin := fi },
      b.read f4.1 (bitVecEquiv P.wb y)) := by
  obtain ⟨σ, s, rfl⟩ := hc
  refine ⟨hJ.sinv.step (Or.inr (Or.inr ⟨_, h, f4, y, bb, ab, ph, o, fi, ⟨σ, s, rfl⟩, hph, rfl,
    hp⟩)), ?_, ?_, ?_, ?_⟩
  · rintro (hq | hq) <;>
    · change ph = _ at hq
      subst hq
      simp [isPre] at hp
  · intro hc'
    exact (Book.read_cut _ _ _).trans (hJ.cut_none hc')
  · intro h' e' hc'
    exact (Book.read_cut _ _ _).trans (hJ.cut_some h' e' hc')
  · intro hm
    have h₀ : SInv { c with σ := σ, sOut := s } := hJ.sinv.calm ⟨σ, s, rfl⟩
    obtain ⟨e', he', hmark⟩ := decCore_mark h₀ hph f4 y bb ab
    have hb := hJ.cut_some h e' he'
    have hm' : (decCore { c with σ := σ, sOut := s } h f4 y bb ab).mark = true := hm
    rw [hmark, decide_eq_true_eq] at hm'
    obtain ⟨rfl, hne⟩ := hm'
    obtain ⟨cut, log, bad⟩ := b
    change cut = some (bitVecEquiv P.wb y, e') at hb
    subst hb
    simp [Book.read_eq, hne]

section Step

variable [Nonempty P.Table] [Nonempty P.OutSeed] (scfg : SimConfig P) (kn : Knobs)

/-- A network activation with no hash call leaves the bookkeeping of the packet hash below. -/
theorem netAct_idle_book (nq : NetQ P) (c : Core P) (hcall : netCall c nq = .idle)
    (b : Book P.Packet P.wb) {OA L V : Type} (ρ : (OA ⊕ ExtractWires P.Packet P.wb) ⊕ L ↪ V)
    {y : (RoutedNetR (OTOutput P.Output) (NetR P) × Core P) × Book P.Packet P.wb}
    (hy : y ∈ OracleComp.support (((hashOf (extractableHash P)).below OA ρ).runFrom
      (netAct scfg kn nq c (V := OA ⊕ L)) b)) :
    y.2 = b := by
  rw [netAct_eq scfg kn nq c .idle _ hcall fun _ => rfl] at hy
  obtain ⟨z, hz, r, -, rfl⟩ := mem_support_runFrom_shape _ _ _ _ _ hy
  rw [mem_support_callH_idle OA ρ b hz]

/-- **An activation with no hash call** (`hashCall q c = idle`) leaves the bookkeeping of the
packet hash below: its only packet-hash call is a forwarded `query`. -/
theorem coreHandle_idle_book (q : RIdx P) (c : Core P) (hcall : Inv.hashCall q c = .idle)
    (b : Book P.Packet P.wb) {V : Type} (ρ : (Empty ⊕ ExtractWires P.Packet P.wb) ⊕ RLend P q ↪ V)
    {y : (RSpec P q × Core P) × Book P.Packet P.wb}
    (hy : y ∈ OracleComp.support (((hashOf (extractableHash P)).below Empty ρ).runFrom
      ((coreHandle scfg kn q).run c) b)) :
    y.2 = b := by
  rcases q with ⟨i, x⟩ | ⟨i, x⟩ | nq
  · exact congrArg Prod.snd ((Machine.mem_support_runFrom_pure _).mp hy)
  · exact congrArg Prod.snd ((Machine.mem_support_runFrom_pure _).mp hy)
  · rcases nq with i | i | ⟨i, m⟩ | cq
    · exact netAct_idle_book scfg kn (.deliver i) c hcall b ρ hy
    · exact netAct_idle_book scfg kn (.read i) c hcall b ρ hy
    · exact netAct_idle_book scfg kn (.inject i m) c hcall b ρ hy
    · cases cq
      · obtain ⟨z, hz, hy⟩ := (Machine.mem_support_runFrom_bind _).mp hy
        rw [(Machine.mem_support_runFrom_pure _).mp hy]
        exact QMachine.mem_support_below_query_inl _ _ _ _ _ hz
      · obtain ⟨z, hz, hy⟩ := (Machine.mem_support_runFrom_bind _).mp hy
        rw [(Machine.mem_support_runFrom_pure _).mp hy]
        exact mem_support_hashOf_query b
          ((hashOf (extractableHash P)).mem_support_below_query_inr Empty ρ HashQ.query _ b hz)

/-- **Every activation keeps the invariant**: from a core and a bookkeeping with `MarkInv`, every
possible result of `coreHandle` run against the packet hash placed below ends in a core and a
bookkeeping with `MarkInv`. -/
theorem MarkInv.step (q : RIdx P) (c : Core P) (b : Book P.Packet P.wb) (hJ : MarkInv (c, b))
    {V : Type} (ρ : (Empty ⊕ ExtractWires P.Packet P.wb) ⊕ RLend P q ↪ V)
    (y : (RSpec P q × Core P) × Book P.Packet P.wb)
    (hy : y ∈ OracleComp.support (((hashOf (extractableHash P)).below Empty ρ).runFrom
      ((coreHandle scfg kn q).run c) b)) :
    MarkInv (y.1.2, y.2) := by
  rcases coreHandle_cases scfg kn q c with ⟨hq, hcall⟩ | ⟨w, c₀, h, hc, hph, -, he⟩ |
    ⟨w, c₀, h, f4, σ, hc, hph, -, -, he⟩
  · rw [coreHandle_idle_book scfg kn q c hcall b ρ hy]
    exact hJ.quiet (hq y.1 (Machine.mem_support_runFrom_fst _ _ _ hy))
  · rw [he] at hy
    obtain ⟨z, hz, r, hr, rfl⟩ := mem_support_runFrom_shape _ _ _ _ _ hy
    obtain ⟨e, rfl⟩ := mem_support_callH_extract Empty ρ h b hz
    obtain ⟨v, hv⟩ := front3_support c₀ h e r hr
    rw [hv]
    exact hJ.front3 hc hph e v
  · rw [he] at hy
    obtain ⟨z, hz, r, hr, rfl⟩ := mem_support_runFrom_shape _ _ _ _ _ hy
    obtain ⟨yv, rfl⟩ := mem_support_callH_read Empty ρ f4.1 b hz
    obtain ⟨bb, ab, ph, o, fi, hr', hp⟩ := decision_support scfg kn c₀ h f4 σ yv r hr
    change MarkInv (r.2, _)
    rw [hr']
    exact hJ.decision hc hph f4 yv bb ab ph o fi hp

end Step

/-! ### The reachable states of the full composite -/

section Full

variable [Nonempty P.Table] [Nonempty P.Seed] [Nonempty P.OutSeed]
  (keyS : ProbComp P.KeyCoins) (scfg : SimConfig P)

/-- The initial states of the full composite: an initial core and the empty bookkeeping. -/
theorem full_init_support (kn : Knobs) (cfg : HybCfg)
    (s : ((SFix P keyS scfg kn cfg).comp (hashOf (extractableHash P))).State)
    (hs : s ∈ ((SFix P keyS scfg kn cfg).comp (hashOf (extractableHash P))).init.eval.support) :
    ∃ d, s = (coreOf cfg d, Book.init) := by
  rw [QMachine.comp_init_eval, PMF.mem_support_bind_iff] at hs
  obtain ⟨sH, hsH, hs⟩ := hs
  rw [PMF.mem_support_map_iff] at hs
  obtain ⟨sM, hsM, rfl⟩ := hs
  obtain ⟨d, rfl⟩ := SFix_init_support keyS scfg kn cfg sM hsM
  change sH ∈ (ProbComp.eval (pure Book.init : ProbComp (Book P.Packet P.wb))).support at hsH
  erw [ProbComp.eval_pure, PMF.support_pure] at hsH
  rw [Set.mem_singleton_iff.mp hsH]
  exact ⟨d, rfl⟩

variable {W : Type} [Wires W] {Ref : Type} [Fintype Ref] [DecidableEq Ref] {α : Type}

/-- **`MarkInv` on the reachable states of the full composite.** -/
theorem reach_markInv (kn : Knobs) (cfg : HybCfg)
    (Y : ProbOracleComp (QPorts W (RLend P) (RSpec P)) α)
    (ρ : DeviceState (Wires.card W) Ref Unit) :
    ∀ x ∈ (((SFix P keyS scfg kn cfg).comp (hashOf (extractableHash P))).runState Y ρ).support,
      MarkInv x.2 :=
  QMachine.runState_comp_support_joint (SFix P keyS scfg kn cfg) (hashOf (extractableHash P))
    MarkInv
    (fun s hs => by
      obtain ⟨d, rfl⟩ := full_init_support keyS scfg kn cfg s hs
      exact markInv_init cfg d)
    (fun q sA sP hJ y hy => MarkInv.step scfg kn q sA sP hJ _ y hy) Y ρ

/-- **`Pr[mark] ≤ ε₂` in the full composite** (steps 5 and 8): under the erase hypothesis `hM`,
if the environment's program makes at most `Qb` packet-hash queries (`bindCost`), the ghost
`mark` is raised in the final core of `(SFix kn cfg).comp (hashOf (extractableHash P))` with
probability at most `extractErr₂ P.wb (Qb + 1) 1`. -/
theorem succProbability_mark_le (kn : Knobs) (cfg : HybCfg) {τ : Type} (g : Core P → τ)
    (hM : ∀ q s s', g s = g s' → UpToExtract (fun x y => x.1 = y.1 ∧ g x.2 = g y.2)
      (((SFix P keyS scfg kn cfg).handle q).run s) (((SFix P keyS scfg kn cfg).handle q).run s'))
    (Y : ProbOracleComp (QPorts W (RLend P) (RSpec P)) α) (ρ : DeviceState (Wires.card W) Ref Unit)
    {Qb : ℕ} (hY : OracleComp.IsCostBounded (portCost (bindCost P)) Y Qb) :
    Game.succProbability ((((SFix P keyS scfg kn cfg).comp (hashOf (extractableHash P))).runState
      Y ρ).map fun x => x.2.1.mark) ≤ extractErr₂ P.wb (Qb + 1) 1 :=
  (Game.succProbability_mono (Cslib.Probability.PMF.map_true_mono _
    (F := fun x => (hashBook x.2).bad)
    fun x hx => (reach_markInv keyS scfg kn cfg Y ρ x hx).mark)).trans
    (succProbability_hashBook_bad_le_full (SFix P keyS scfg kn cfg) g hM Y ρ
      (SFix_link_cost_bind scfg kn keyS cfg hashCost le_rfl (fun _ => rfl) (fun _ => le_rfl) W hY)
      (SFix_link_cost_read scfg kn keyS cfg hashReadCost rfl (fun _ => rfl) (fun _ => le_rfl) W Y))

/-- **`Pr[mark] ≤ ε₂` at the knobs of the configuration**: `succProbability_mark_le` at
`kn = cfg.knobs`. -/
theorem succProbability_mark_le_cfg (cfg : HybCfg) {τ : Type} (g : Core P → τ)
    (hM : ∀ q s s', g s = g s' → UpToExtract (fun x y => x.1 = y.1 ∧ g x.2 = g y.2)
      (((SFix P keyS scfg cfg.knobs cfg).handle q).run s)
      (((SFix P keyS scfg cfg.knobs cfg).handle q).run s'))
    (Y : ProbOracleComp (QPorts W (RLend P) (RSpec P)) α) (ρ : DeviceState (Wires.card W) Ref Unit)
    {Qb : ℕ} (hY : OracleComp.IsCostBounded (portCost (bindCost P)) Y Qb) :
    Game.succProbability ((((SFix P keyS scfg cfg.knobs cfg).comp
      (hashOf (extractableHash P))).runState Y ρ).map fun x => x.2.1.mark) ≤
        extractErr₂ P.wb (Qb + 1) 1 :=
  succProbability_mark_le keyS scfg cfg.knobs cfg g hM Y ρ hY

end Full

end QromOT.BatchOTq.Sender.Bridge
