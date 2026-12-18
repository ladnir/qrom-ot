import QromOT.Grouped.Certified.HonestSlot.MachineAux.State
import QromOT.Grouped.Certified.HonestSlot.MachineAux.Step
import QromOT.Grouped.Certified.HonestSlot.MachineAux.Programs
import QromOT.Grouped.Certified.Sender.AssemblyAux.Common

/-! # X5m1: the uniform honest-slot reduction machine

The analogue of X4m1 (`Sender/Machine.lean`) for the both-honest slot. `honestMachine G sid w
fake k C` is one machine per security parameter `k` (the corruption set `C : Finset (Fin 0)` of
the reduction is ignored), with private register `Fin (w.eval k)` (the scratch of the clean gate,
`honest_scratch`), the ports of `encoding k` (`XL`, `XR`) and state `HonestState Sid k`
(`MachineAux/State.lean`: stored descriptor banks, boot patch, programmed cache, tape coins, lazy
clock and cache).
Its handles are those of X5g's clean book machine `gateHonest` (`cleanBook` of `honestAct`), with
the tape data moved from the machine into the state:

* classical call `i` (party, control, network): `st.classical fake i`, W8's lazy step
  `val st.table (Lazy.lazyStep st.sender st.first st.receiver.choice st.receiver.matrix fake i
  (st.clock, st.lazy))` on the table the parties read (`st.table`, the patch over the table of
  the stored local bank); the clock and lazy cache are updated, the rest of the state is kept;
* eval: the issue of `compile G (st.param sid)` on the `w.eval k` scratch wires, where
  `st.param sid = viewParam sid (st.view sid) st.rows` (the form of `view_guarded_ppt`);
* program `(c, ws)`: `CacheList.program c ws st.cache`.

Its boot is `honestBoot Sid k w = pure (bootState Sid k w)` (deterministic; `init` is the boot of the
empty word).

* **`honestMachine_gate`**: booted at `tapeState t ch`, the machine has the run of
  `gateHonest G sid (rowList k) (indexList k) fake t ch (w.eval k)` for every caller and device
  (`QMachine.run_eq_of_map` along `ofGate`, `table_tapeState` by `ofSeeds_table`; the stored banks
  of `tapeState` are `localBank k t.seed`, `foreignBank k t.foreign`, so the gate parameter is
  `cacheParam` of the seeds by definition).
* **`honestMachine_fixedHonest`**: booted from the input word `honestInput (tapeWord t) cw z
  (sideWord Sid Q k) x`, the machine has the law of X5t's `fixedHonest … fake t (assembleWord (k,
  encProd (cw, x)))`, for every allowed caller within the write budget `limit` when the scratch
  covers the gate's work (`fixedHonest_gate`, `bootState_input`).
* **`honestMachine_run`**: the same at `slotInput z side c k (tapeWord t) x` with `side k =
  sideWord Sid (q k) k`: verbatim the `run` field of `HonestMachineAt` (hence the `run`
  hypothesis of `honest_mixture_aux`), given `E.allowed sid ∅` of the caller (`joint_allowed … ∅`).

## Word lemmas of the classical steps

* `classical_eq`: the classical step is `stepWith` (`MachineAux/Step.lean`) of the two read values
  `st.replyVal = val st.table (Reads.reply st.sender st.first)` and `st.payVal M δ u = val st.table
  (Reads.payload st.sender M δ u)`; `classical_party`, `classical_control` (no reads) and
  `classical_network` (`answerWith` at `ask q st.clock`, clock `tick q st.clock`).
* `reply_word`: X1p2b's program at `st.replyIndex` returns `word … st.replyVal` against every
  oracle; `payload_word`: X1p4's program at `st.payIndex M δ u` returns `word … (st.payVal M δ u)`.

## Interface for X5m2 (the certificate)

* `Mach k C := honestMachine G sid w fake k C`, `boot k w := honestBoot Sid k w`,
  `side k := sideWord Sid (q k) k` (`sideWord_poly`), `O k := Fin (w.eval k)` with `w` from
  `honest_scratch` (at `rowList`, `indexList`: `nodup_rowList`, `nodup_indexList`).
* `run` of `HonestMachineAt`: `honestMachine_run` with `ok := joint_allowed (E k) sid ∅ (A k) (Z k)
  k (z k)` and `hY` from the write budget `limit`.
* State: `HonestState Sid k`. The codec encodes the two stored banks (plain bank words), the patch
  (entry words), the cache (session and entry words), the coins (`State.sender k`, `Wire.first k`,
  the receiver code), the
  clock and the lazy cache (`Option (Response × L)`, `Option Payload`: presence bit and
  `(Wire.response k).prod (bitsCode (label k))`, `flight6`). `HonestState.view`,
  `HonestState.readView` and `HonestState.rows` must be polynomial time in the codec.
* Handles, by `rfl` (`machine_classical`, `machine_eval`, `machine_program`). The classical handle
  is `pure`; it only changes the clock and the lazy cache (fixed width up to the presence bits);
  program grows the cache by the batch (`CacheList.length_program`); eval keeps the state.
* Polynomial time: classical calls by `classical_eq`: the party and control branches are pure
  functions of the clock; the network branch runs `progs.reply` at `st.replyIndex` and (only for an
  uncached `.last σ M`) `progs.payload` at `st.payIndex M' δ u` with `(σ', M') = pick fake σ M`,
  `δ = (c.getD r).2`, `u = corr … δ σ'`, and assembles `answerWith` (`reply_word`, `payload_word`:
  the programs have the same runs as the `pure` words against every oracle). Eval by
  `view_guarded_ppt G sid w` with `f := fun st => st.view sid`, `rows := HonestState.rows`.
* Boot: `bootState` is total and deterministic (`MachineAux/State.lean`); its parts are
  `undelimit`/`dropDelimited` projections, the tape format and the modulus words of the side word
  (`formatOf`, `localModsOf`, `foreignModsOf`: copied, never computed), `readSome (tapeCode …)`,
  `challengeOf`, `assembleWord`, `honestPatch` over `rowList`, `indexList`, the bank
  normalization `normBanks` (`normBanks_ppt`), and the explicit defaults `SimState.tapeDefault`
  (all-zero word), `defaultLoc`, `defaultFor` (zero modulus words, `defaultBanks_ppt`).
-/
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1600000
set_option synthInstance.maxSize 4096
namespace QromOT.BatchOT.Grouped.Lattice.Certified.HonestSlotMachine
open Cslib Cslib.Quantum Cslib.Probability Cslib.Crypto.Protocols.UC Cslib.Crypto.Protocols.UC.Quantum
open QromOT.BatchOTq QromOT.BatchOT.Grouped.Shape QromOT.BatchOT.Grouped.Shape.Encoding
open QromOT.BatchOT.Grouped.Lattice.FourWay QromOT.BatchOT.Grouped.Lattice.Certified.Seeded
open QromOT.BatchOT.Global QromOT.BatchOT.Global.CertifiedGate
open QromOT.BatchOT.Global.CertifiedNetworkPorts (word)
open QromOT.BatchOT.Global.CertifiedNetworkCodecs (flight6)
open Cslib.Encoding (encProd encBits)
open FS.Seeded FS.Growing Direct Gate SenderMachine

variable {Sid : Type} [Session Sid]

/-! ### The classical step of a state -/

namespace HonestState
variable {k : ℕ} (st : HonestState Sid k) (fake : Bool)

/-- **The classical step of a state**: W8's lazy step on the table the parties read; it updates
the clock and the lazy cache. -/
def classical (i : _) : CR (shape k) i × HonestState Sid k :=
  let y := val st.table (Lazy.lazyStep st.sender st.first st.receiver.choice st.receiver.matrix fake
    i (st.clock, st.lazy))
  (y.1, {st with clock := y.2.1, lazy := y.2.2})

/-- The reply the parties read. -/
def replyVal : (shape k).Response × (batch k).L := val st.table (Reads.reply st.sender st.first)

/-- The payload the parties read at pairs `M`, offset `δ` and correction `u`. -/
def payVal (M : (batch k).Pairs) (δ : (batch k).L) (u : Correction (batch k)) : Payload (batch k) :=
  val st.table (Reads.payload st.sender M δ u)

/-- The index of the reply program at a state. -/
def replyIndex : ReplyIndex Sid := ⟨st.readView, st.sender, st.first⟩

/-- The index of the payload program at a state. -/
def payIndex (M : (batch k).Pairs) (δ : (batch k).L) (u : Correction (batch k)) : PayIndex Sid :=
  ⟨st.readView, st.sender, M, δ, u⟩

/-- **The classical step from the two read values** (`val_lazyStep`). -/
theorem classical_eq (i : _) :
    st.classical fake i =
      let y := stepWith st.sender st.first st.receiver.choice st.receiver.matrix fake st.replyVal
        st.payVal i (st.clock, st.lazy)
      (y.1, {st with clock := y.2.1, lazy := y.2.2}) := by
  simp only [classical, val_lazyStep]
  rfl

theorem classical_party (j : Fin 2) (u : BatchInput (batch k)) :
    st.classical fake (.inl (j, u)) =
      ((inputStep j u st.clock.ideal).1,
        {st with clock := PublicRun.accept (inputStep j u st.clock.ideal).2 st.clock}) := by
  rw [classical_eq]
  rfl

theorem classical_control (e : _) : st.classical fake (.inr (.inl e)) = (.inl none, st) := by
  rw [classical_eq]
  rfl

theorem classical_network (q : (shape k).Schedule) :
    st.classical fake (.inr (.inr q)) =
      (.inr (answerWith st.sender st.first st.receiver.choice st.receiver.matrix fake st.replyVal
          st.payVal (Lazy.ask q st.clock) st.lazy).1,
        {st with
          clock := Lazy.tick q st.clock
          lazy := (answerWith st.sender st.first st.receiver.choice st.receiver.matrix fake
            st.replyVal st.payVal (Lazy.ask q st.clock) st.lazy).2}) := by
  rw [classical_eq]
  rfl

end HonestState

/-! ### The read values on words -/

section Words
variable {Op : Type} [DecidableEq Op] [Finite Op] (progs : LazyPrograms Sid Op) {k : ℕ}
  (st : HonestState Sid k) {State : Type} (oracle : Op × List Bool → StateT State PMF (List Bool))
  (s : State)

/-- **The reply on words is X1p2b's program** at the reply index of the state. -/
theorem reply_word :
    ProbOracleComp.runWith oracle (progs.reply.run st.replyIndex) s =
      PMF.pure (word ((Wire.response k).prod (bitsCode (label k))) st.replyVal, s) :=
  ReplyProgram.run_eq progs.reply st.replyIndex oracle s

/-- **The payload on words is X1p4's program** at the payload index of the state. -/
theorem payload_word (M : (batch k).Pairs) (δ : (batch k).L) (u : Correction (batch k)) :
    ProbOracleComp.runWith oracle (progs.payload.run (st.payIndex M δ u)) s =
      PMF.pure (word (flight6 (batch k) (Wire.fields k)) (st.payVal M δ u), s) :=
  PayProgram.run_eq progs.payload (st.payIndex M δ u) oracle s

end Words

/-! ### The machine -/

variable [DecidableEq Sid]

/-- **The uniform honest-slot reduction machine.** -/
def honestMachine (G : GateCircuit Sid) (sid : Sid) (w : Polynomial ℕ) (fake : Bool) (k : ℕ)
    (_ : Finset (Fin 0)) :
    QMachine (Fin (w.eval k)) (fun _ : Empty => Empty) OracleSpec.empty
      (encoding (Sid := Sid) k).XL (XR (shape k) Sid) where
  State := HonestState Sid k
  init := pure (bootState Sid k [])
  handle
    | .inl i => fun st => pure (st.classical fake i)
    | .inr (_, .eval) => fun st => do
      (compile G (st.param sid)).issue (w.eval k)
      pure ((), st)
    | .inr (c, .program ws) => fun st =>
      let r := CacheList.program c ws st.cache
      pure (r.1, {st with cache := r.2})

variable (Sid) in
/-- **The boot** of the machine: deterministic, from the security parameter and the input word. -/
def honestBoot (k : ℕ) (w : List Bool) : ProbComp (HonestState Sid k) :=
  pure (bootState Sid k w)

/-! ### The handles -/

section Cases
variable (G : GateCircuit Sid) (sid : Sid) (w : Polynomial ℕ) (fake : Bool) (k : ℕ)
  (C : Finset (Fin 0)) (st : HonestState Sid k)

theorem machine_classical (i : _) :
    ((honestMachine G sid w fake k C).handle (.inl i)).run st = pure (st.classical fake i) := rfl

theorem machine_eval (c : GlobalPort.Caller (ProgrammableRO.Position Sid 2)) :
    ((honestMachine G sid w fake k C).handle (.inr (c, .eval))).run st =
      ((compile G (st.param sid)).issue (w.eval k) >>= fun _ => pure ((), st)) := rfl

theorem machine_program (c : GlobalPort.Caller (ProgrammableRO.Position Sid 2))
    (ws : ProgrammableRO.Writes (shape k).Value) :
    ((honestMachine G sid w fake k C).handle (.inr (c, .program ws))).run st =
      pure ((CacheList.program c ws st.cache).1,
        {st with cache := (CacheList.program c ws st.cache).2}) := rfl

end Cases

/-! ### The run on a tape -/

section Run
variable {k Q : ℕ}

/-- The machine state of a state of the clean gate machine on a tape. -/
def ofGate (t : HonestTape Sid k Q) (ch : Switch.Challenge (shape k))
    (s : (PublicRun.Clock (batch k) × Lazy.Cache (shape k)) × CacheList (shape k) Sid) :
    HonestState Sid k :=
  {tapeState t ch with clock := s.1.1, lazy := s.1.2, cache := s.2}

omit [DecidableEq Sid] in
/-- **The classical step of a mapped state is the lazy action of the tape.** -/
theorem classical_ofGate (fake : Bool) (t : HonestTape Sid k Q) (ch : Switch.Challenge (shape k))
    (s : (PublicRun.Clock (batch k) × Lazy.Cache (shape k)) × CacheList (shape k) Sid) (i : _) :
    (ofGate t ch s).classical fake i =
      ((honestAct fake t ch i s.1).1, ofGate t ch ((honestAct fake t ch i s.1).2, s.2)) := by
  have h : (ofGate t ch s).table = t.honestTable ch := table_tapeState t ch
  unfold HonestState.classical
  rw [h]
  rfl

variable (G : GateCircuit Sid) (sid : Sid) (w : Polynomial ℕ) (fake : Bool)
  {W Ref α : Type} [Wires W] [Fintype Ref] [DecidableEq Ref]

/-- **X5m1: booted at a tape state, the uniform machine runs as the clean gate machine** on that
tape and challenge, for every caller and device. -/
theorem honestMachine_gate (t : HonestTape Sid k Q) (ch : Switch.Challenge (shape k))
    (Y : (encoding (Sid := Sid) k).CallerProgram W α) (ρ : Encoding.Device W Ref) :
    ({honestMachine G sid w fake k ∅ with init := pure (tapeState t ch)} :
        QMachine _ _ _ _ _).run Y ρ =
      (gateHonest G sid (rowList k) (indexList k) fake t ch (w.eval k)).run Y ρ := by
  refine (QMachine.run_eq_of_map (gateHonest G sid (rowList k) (indexList k) fake t ch (w.eval k))
    ({honestMachine G sid w fake k ∅ with init := pure (tapeState t ch)} :
      QMachine _ _ _ _ _) (ofGate t ch) ?_ ?_ Y ρ).symm
  · change (ProbComp.eval (pure (tapeState t ch))) =
      (ProbComp.eval (pure (((.start none none, none, none) : PublicRun.Clock (batch k) ×
        Lazy.Cache (shape k)), ([] : CacheList (shape k) Sid)))).map (ofGate t ch)
    rw [ProbComp.eval_pure, ProbComp.eval_pure, PMF.pure_map]
    rfl
  · rintro (i | ⟨c, _ | ws⟩) s
    · refine (map_pure _ _).trans ?_
      change _ = pure ((ofGate t ch s).classical fake i)
      rw [classical_ofGate]
    · change _ <$> (_ >>= fun _ => pure _) = _ >>= fun _ => pure _
      rw [map_bind]
      exact bind_congr fun _ => map_pure _ _
    · exact map_pure _ _

/-- **X5m1: booted from the input word, the uniform machine has the law of the fixed-tape honest
test**, for every allowed caller programming at most `limit` cells when the `w.eval k` scratch
wires cover the gate's work at every cache of at most `limit` cells (`honest_scratch`) and the side
word carries the tape format `Q`. -/
theorem honestMachine_fixedHonest (t : HonestTape Sid k Q) (cw z x : List Bool) {limit : ℕ}
    (hs : ∀ cache : CacheList (shape k) Sid, cache.length ≤ limit →
      G.work (cacheParam k sid t.seed t.foreign (honestPatch (rowList k) (indexList k) t
        (challengeOf k (assembleWord (k, encProd encBits encBits (cw, x)))))
        cache) ≤ w.eval k)
    {Y : (encoding (Sid := Sid) k).CallerProgram W Bool}
    (ok : (encoding (Sid := Sid) k).allowed sid ∅ Y)
    (hY : OracleComp.IsCostBounded (portCost writePrice) Y limit) (ρ : Encoding.Device W Ref) :
    ({honestMachine G sid w fake k ∅ with
        init := honestBoot Sid k (honestInput (tapeWord Sid k Q t) cw z (sideWord Sid Q k) x)} :
        QMachine _ _ _ _ _).run Y ρ =
      fixedHonest (encoding (Sid := Sid) k) sid Y ρ fake t
        (assembleWord (k, encProd encBits encBits (cw, x))) := by
  rw [fixedHonest_gate G sid (mem_rowList k) (mem_indexList k) fake t _ hs ok hY ρ, honestBoot,
    bootState_input t cw z x]
  exact honestMachine_gate G sid w fake t _ Y ρ

omit [Session Sid] [DecidableEq Sid] in
/-- The input word of the assembly is the machine's input word. -/
theorem slotInput_eq (z side : ℕ → List Bool) (c : ∀ k, Context k) (k : ℕ) (τ x : List Bool) :
    slotInput z side c k τ x = honestInput τ (contextWord k (c k)) (z k) (side k) x := rfl

/-- **X5m1 in the form of `HonestMachineAt.run`**: booted from `slotInput z side c k (tapeWord t)
x` with the side word `sideWord Sid (q k) k` (tape format and true modulus words), the machine has
the law of `fixedHonest` at the challenge word of `honest_mixture_aux`. -/
theorem honestMachine_run {z side : ℕ → List Bool} {c : ∀ k, Context k} {q : ℕ → ℕ}
    (hside : ∀ k, side k = sideWord Sid (q k) k) (k : ℕ) (t : HonestTape Sid k (q k))
    (x : List Bool)
    {limit : ℕ}
    (hs : ∀ cache : CacheList (shape k) Sid, cache.length ≤ limit →
      G.work (cacheParam k sid t.seed t.foreign (honestPatch (rowList k) (indexList k) t
        (challengeOf k (assembleWord (k, encProd encBits encBits (contextWord k (c k), x)))))
        cache) ≤ w.eval k)
    {Y : (encoding (Sid := Sid) k).CallerProgram W Bool}
    (ok : (encoding (Sid := Sid) k).allowed sid ∅ Y)
    (hY : OracleComp.IsCostBounded (portCost writePrice) Y limit) (ρ : Encoding.Device W Ref) :
    ({honestMachine G sid w fake k ∅ with
        init := honestBoot Sid k (slotInput z side c k (tapeWord Sid k (q k) t) x)} :
        QMachine _ _ _ _ _).run Y ρ =
      fixedHonest (encoding (Sid := Sid) k) sid Y ρ fake t
        (assembleWord (k, encProd encBits encBits (contextWord k (c k), x))) := by
  rw [slotInput_eq, hside k]
  exact honestMachine_fixedHonest G sid w fake t _ _ x hs ok hY ρ

end Run

end QromOT.BatchOT.Grouped.Lattice.Certified.HonestSlotMachine
