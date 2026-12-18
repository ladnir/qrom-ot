import QromOT.Grouped.Certified.Sender.MachineAux.Network
import QromOT.Grouped.Certified.Honest.Party

/-! # X4m1: the uniform corrupt-sender reduction machine

`senderMachine G sid w Q k C` is one machine per security parameter `k` (the corruption set
`C : Finset (Fin 0)` of the reduction is ignored), with private register `Fin (w.eval k)` (the
scratch of the clean gate, `sender_scratch`), the ports of `encoding k` (`XL`, `XR`) and state
`SenderState Sid k` (`MachineAux/Boot.lean`: stored banks, boot patch, programmed cache, memory). The
sender is corrupt (`{0}`). Its five handles are those of the clean gate machine `cleanOn`
(`Reduction/Gate/RunAux/Clean.lean`), with the tape data moved from the machine into the state:

* party `(i, x)`: `party {0} i x st.memory`; on words this is `HonestParty.wordStep` (`party_word`);
* control without a schedule: `.inl none`;
* network `q`: `networkAt (st.view sid).table {0} q st.memory`; on words this is X1n's program at
  the table fetcher, `hp.run (st.netIndex sid q)` (`network_word`, for every `hp : NetProgram`);
* eval: the issue of `compile G (st.param sid)` on the `w.eval k` scratch wires, where
  `st.param sid = viewParam sid (st.view sid) st.rows` (the form of `view_guarded_ppt`);
* program `(c, ws)`: `CacheList.program c ws st.cache`.

Its boot is `senderBoot Sid Q k w = pure (bootState Sid Q k w)` (deterministic; `init` is the boot of
the empty word).

* **`senderMachine_gate`**: booted at `tapeState t b A a ch`, the machine has the run of
  `gateSender G sid (rowList k) (indexList k) t b A a ch (w.eval k)` for every caller and device
  (`QMachine.run_eq_of_map` along `ofGate`, `view_table_tape`).
* **`senderMachine_fixedTest`**: booted from the input word of `sender_mixture_aux`, the machine has
  the law of the fixed-tape test `fixedTest`, for every caller within the write budget `limit` when
  the scratch covers the gate's work (`fixedTest_gate`, `bootState_input`).

## Interface for X4m2 (the certificate)

* `M k C := senderMachine G sid w Q k C`, `boot k w := senderBoot Sid Q k w`, `own k := Fin.valEmbedding`.
* State: `SenderState Sid k`. The codec encodes the stored banks (plain bank words, re-parsed
  and normalized to well-formed banks by `normBanks`), the patch (entry words), the cache
  (session and entry words) and the memory (`memoryCodeX2`).
  `SenderState.view` and `SenderState.rows` must be polynomial time in the codec
  (`hf` of `view_guarded_ppt`, `hr`).
* Handles, by `rfl` (`machine_party`, `machine_control`, `machine_network`, `machine_eval`,
  `machine_program`). The classical handles are `pure`; party and network have no growth
  (memory words have fixed width, `memory_fixed`); program grows the cache by the batch
  (`CacheList.length_program`); eval keeps the state.
* Polynomial time: party by `wordStep_ppt` and `party_word` after normalizing the request word;
  network by `hp.ppt` and `network_word` (the program has the same runs as the `pure` word of the
  step against every oracle, which is the semantic content of `IsOraclePPTOn`); eval by
  `view_guarded_ppt G sid w` with `f := fun st => st.view sid`, `rows := SenderState.rows`.
* Boot: `bootState` is total and deterministic (`MachineAux/Boot.lean`); its parts are
  `undelimit`/`dropDelimited` projections, `readSome (tapeCode …)`, `readWord slotCode`,
  `challengeOf`, `assembleWord`, `tapePatch` over `rowList`, `indexList`, `SenderTape.memory`.
-/
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1600000
set_option synthInstance.maxSize 4096
namespace QromOT.BatchOT.Grouped.Lattice.Certified.SenderMachine
open Cslib Cslib.Quantum Cslib.Probability Cslib.Crypto.Protocols.UC Cslib.Crypto.Protocols.UC.Quantum
open QromOT.BatchOTq QromOT.BatchOT.Grouped.Shape QromOT.BatchOT.Grouped.Shape.Encoding
open QromOT.BatchOT.Grouped.Lattice.FourWay QromOT.BatchOT.Grouped.Lattice.Certified.Seeded
open QromOT.BatchOT.Global QromOT.BatchOT.Global.CertifiedGate
open QromOT.BatchOT.Global.CertifiedNetworkPorts (word)
open QromOT.BatchOT.Global.CertifiedNetworkCodecs (partyRequest partyReply)
open Cslib.Encoding (encProd encBits)
open FS.Seeded FS.Growing Direct Gate

variable {Sid : Type} [Session Sid] [DecidableEq Sid]

/-- The network index of a state and a schedule (`{0}` corrupt). -/
def SenderState.netIndex {k : ℕ} (st : SenderState Sid k) (sid : Sid) (q : (shape k).Schedule) :
    NetIndex Sid :=
  ⟨st.view sid, {0}, q, st.memory⟩

/-! ### The machine -/

/-- **The uniform corrupt-sender reduction machine.** -/
def senderMachine (G : GateCircuit Sid) (sid : Sid) (w Q : Polynomial ℕ) (k : ℕ)
    (_ : Finset (Fin 0)) :
    QMachine (Fin (w.eval k)) (fun _ : Empty => Empty) OracleSpec.empty
      (encoding (Sid := Sid) k).XL (XR (shape k) Sid) where
  State := SenderState Sid k
  init := pure (bootState Sid Q k [])
  handle
    | .inl (.inl (i, x)) => fun st =>
      let y := party {0} i x st.memory
      pure (y.1, {st with memory := y.2})
    | .inl (.inr (.inl _)) => fun st => pure (.inl none, st)
    | .inl (.inr (.inr q)) => fun st =>
      let y := networkAt (st.view sid).table {0} q st.memory
      pure (.inr y.1, {st with memory := y.2})
    | .inr (_, .eval) => fun st => do
      (compile G (st.param sid)).issue (w.eval k)
      pure ((), st)
    | .inr (c, .program ws) => fun st =>
      let r := CacheList.program c ws st.cache
      pure (r.1, {st with cache := r.2})

variable (Sid) in
/-- **The boot** of the machine: deterministic, from the security parameter and the input word. -/
def senderBoot (Q : Polynomial ℕ) (k : ℕ) (w : List Bool) : ProbComp (SenderState Sid k) :=
  pure (bootState Sid Q k w)

/-! ### The handles -/

section Cases
variable (G : GateCircuit Sid) (sid : Sid) (w Q : Polynomial ℕ) (k : ℕ) (C : Finset (Fin 0))
  (st : SenderState Sid k)

theorem machine_party (i : Fin 2) (x : BatchInput (batch k)) :
    ((senderMachine G sid w Q k C).handle (.inl (.inl (i, x)))).run st =
      pure ((party {0} i x st.memory).1, {st with memory := (party {0} i x st.memory).2}) := rfl

theorem machine_control (u : _) :
    ((senderMachine G sid w Q k C).handle (.inl (.inr (.inl u)))).run st = pure (.inl none, st) :=
  rfl

theorem machine_network (q : (shape k).Schedule) :
    ((senderMachine G sid w Q k C).handle (.inl (.inr (.inr q)))).run st =
      pure (.inr (networkAt (st.view sid).table {0} q st.memory).1,
        {st with memory := (networkAt (st.view sid).table {0} q st.memory).2}) := rfl

theorem machine_eval (c : GlobalPort.Caller (ProgrammableRO.Position Sid 2)) :
    ((senderMachine G sid w Q k C).handle (.inr (c, .eval))).run st =
      ((compile G (st.param sid)).issue (w.eval k) >>= fun _ => pure ((), st)) := rfl

theorem machine_program (c : GlobalPort.Caller (ProgrammableRO.Position Sid 2))
    (ws : ProgrammableRO.Writes (shape k).Value) :
    ((senderMachine G sid w Q k C).handle (.inr (c, .program ws))).run st =
      pure ((CacheList.program c ws st.cache).1, {st with cache := (CacheList.program c ws st.cache).2}) :=
  rfl

end Cases

/-! ### The classical steps on words -/

omit [DecidableEq Sid] in
/-- **The party step on words is `wordStep`** (X2p): on the canonical request and memory words it
returns the reply word and the memory word of the machine's party step. -/
theorem party_word {k : ℕ} (st : SenderState Sid k) (i : Fin 2) (x : BatchInput (batch k)) :
    HonestParty.wordStep (k, {0}, word (partyRequest (batch k) (Wire.fields k)) (i, x),
        word (memoryCodeX2.code k) st.memory) =
      (word (partyReply (batch k) (Wire.fields k)) (party {0} i x st.memory).1,
        word (memoryCodeX2.code k) (party {0} i x st.memory).2) :=
  HonestParty.wordStep_exact k {0} i x st.memory

/-- **The network step on words is X1n's program** at the table fetcher: against every stateful
oracle, `hp.run` at the network index of the state returns the code word of the machine's network
step and leaves the oracle state unchanged. -/
theorem network_word {Op : Type} [DecidableEq Op] [Finite Op] (hp : NetProgram Sid Op) {k : ℕ}
    (st : SenderState Sid k) (sid : Sid) (q : (shape k).Schedule) {State : Type}
    (oracle : Op × List Bool → StateT State PMF (List Bool)) (s : State) :
    ProbOracleComp.runWith oracle (hp.run (st.netIndex sid q)) s =
      PMF.pure (word ((Wire.realReply k).prod (memoryCodeX2.code k))
        (networkAt (st.view sid).table {0} q st.memory), s) :=
  hp.run_eq _ oracle s

/-! ### The run on a tape -/

section Run
variable {k Q' : ℕ}

/-- The machine state of a state of the clean gate machine on a tape. -/
def ofGate (t : SenderTape Sid k Q') (b : (shape k).A) (A : Finset (shape k).A) (a : (shape k).A)
    (ch : Switch.Challenge (shape k)) (s : (shape k).Memory × CacheList (shape k) Sid) :
    SenderState Sid k :=
  {tapeState t b A a ch with cache := s.2, memory := s.1}

/-- **The view of a mapped state reads the direct machine's local table.** -/
theorem view_table_tape (sid : Sid) (t : SenderTape Sid k Q') (b : (shape k).A)
    (A : Finset (shape k).A) (a : (shape k).A) (ch : Switch.Challenge (shape k))
    (s : (shape k).Memory × CacheList (shape k) Sid) :
    ((ofGate t b A a ch s).view sid).table = directTable sid (directBase sid t b A a ch) s.2 := by
  rw [show ((ofGate t b A a ch s).view sid).table = _ from TableView.ofSeeds_table k t.seed
      t.foreign (tapePatch (rowList k) (indexList k) t b A a ch) (localEntries sid s.2),
    directTable_overlay sid _ s.2 (tapePatch (rowList k) (indexList k) t b A a ch)
    (Seeded.table (polyHashes k) t.seed) fun x => ?_]
  · rw [overlay_append]
  · rw [directBase_self, tapePatch, overlay_patch (mem_rowList k) (mem_indexList k)]
    rfl

variable (G : GateCircuit Sid) (sid : Sid) (w Q : Polynomial ℕ)
  {W Ref α : Type} [Wires W] [Fintype Ref] [DecidableEq Ref]

/-- **X4m1: booted at a tape state, the uniform machine runs as the clean gate machine** on that
tape, slots and challenge, for every caller and device. -/
theorem senderMachine_gate (t : SenderTape Sid k (Q.eval k)) (b : (shape k).A)
    (A : Finset (shape k).A) (a : (shape k).A) (ch : Switch.Challenge (shape k))
    (Y : (encoding (Sid := Sid) k).CallerProgram W α) (ρ : Encoding.Device W Ref) :
    ({senderMachine G sid w Q k ∅ with init := pure (tapeState t b A a ch)} :
        QMachine _ _ _ _ _).run Y ρ =
      (gateSender G sid (rowList k) (indexList k) t b A a ch (w.eval k)).run Y ρ := by
  refine (QMachine.run_eq_of_map (gateSender G sid (rowList k) (indexList k) t b A a ch (w.eval k))
    ({senderMachine G sid w Q k ∅ with init := pure (tapeState t b A a ch)} :
      QMachine _ _ _ _ _) (ofGate t b A a ch) ?_ ?_ Y ρ).symm
  · change (ProbComp.eval (pure (tapeState t b A a ch))) =
      (ProbComp.eval (pure (t.memory b, ([] : CacheList (shape k) Sid)))).map (ofGate t b A a ch)
    rw [ProbComp.eval_pure, ProbComp.eval_pure, PMF.pure_map]
    rfl
  · rintro ((⟨i, x⟩ | _ | q) | ⟨c, _ | ws⟩) ⟨mem, cache⟩
    · exact map_pure _ _
    · exact map_pure _ _
    · refine (map_pure _ _).trans ?_
      have h := view_table_tape sid t b A a ch (mem, cache)
      change _ = pure (Sum.inr (networkAt ((ofGate t b A a ch (mem, cache)).view sid).table {0} q
          mem).1, {ofGate t b A a ch (mem, cache) with memory :=
            (networkAt ((ofGate t b A a ch (mem, cache)).view sid).table {0} q mem).2})
      rw [h]
      rfl
    · change _ <$> (_ >>= fun _ => pure _) = _ >>= fun _ => pure _
      rw [map_bind]
      exact bind_congr fun _ => map_pure _ _
    · exact map_pure _ _

/-- **X4m1: booted from the input word, the uniform machine has the law of the fixed-tape test**
(the `run` hypothesis of `sender_mixture_aux`), for every caller programming at most `limit` cells
when the `w.eval k` scratch wires cover the gate's work at every cache of at most `limit` cells
(`sender_scratch`). -/
theorem senderMachine_fixedTest (t : SenderTape Sid k (Q.eval k)) (b : (shape k).A)
    (A : Finset (shape k).A) (a : (shape k).A) (cw z x : List Bool) {limit : ℕ}
    (hs : ∀ cache : CacheList (shape k) Sid, cache.length ≤ limit →
      G.work (cacheParam k sid t.seed t.foreign (tapePatch (rowList k) (indexList k) t b A a
        (challengeOf k (assembleWord (k, encProd encBits encBits (cw, x))))) cache) ≤ w.eval k)
    {Y : (encoding (Sid := Sid) k).CallerProgram W Bool}
    (hY : OracleComp.IsCostBounded (portCost writePrice) Y limit) (ρ : Encoding.Device W Ref) :
    ({senderMachine G sid w Q k ∅ with
        init := senderBoot Sid Q k (inputWord (tapeWord Sid k (Q.eval k) t) cw
          (auxWord (b, A, a) z) x)} : QMachine _ _ _ _ _).run Y ρ =
      fixedTest (encoding (Sid := Sid) k) sid Y ρ b A a t
        (assembleWord (k, encProd encBits encBits (cw, x))) := by
  rw [fixedTest_gate G sid (mem_rowList k) (mem_indexList k) t b A a _ hs hY ρ, senderBoot,
    bootState_input]
  exact senderMachine_gate G sid w Q t b A a _ Y ρ

end Run

end QromOT.BatchOT.Grouped.Lattice.Certified.SenderMachine
