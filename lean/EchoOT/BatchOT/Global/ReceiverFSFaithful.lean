import EchoOT.BatchOT.Global.ReceiverFSContext
import CslibFrontier.Crypto.Protocols.UC.Quantum.Worlds

/-! # Exact transport of the full honest receiver-corrupt FS schedule -/
noncomputable section
namespace EchoOT.BatchOT.Global.ReceiverFSFaithful

open Cslib Cslib.Quantum Cslib.Crypto.Protocols.UC Cslib.Crypto.Protocols.UC.Quantum
open EchoOT.BatchOTq ReceiverFSContext ReceiverHybridSource Programmable FourPort FixedTables

variable {P : Params} {Sid : Type} {a b : ℕ} [DecidableEq Sid]

/-- Deterministic classical transition of the native network in this
corruption case. Only a receiver-side injection activates the sender. -/
def classical : ClassicalQuery P → FS.State P → FS.Step P
  | .deliver i, s => if i = 0 then FS.senderStep s else (none,s)
  | .read i, s => ((if i = 0 then s.fromSender else s.fromReceiver),s)
  | .inject i m, s =>
    if i = 1 then FS.senderStep {s with fromReceiver := some m} else (none,s)

omit [DecidableEq Sid] in
theorem baseNetwork_classical (q : ClassicalQuery P) (s : FS.State P) :
    baseNetwork q s = pure (classical q s) := by
  cases q with
  | deliver i => fin_cases i <;> rfl
  | read i => rfl
  | inject i m => fin_cases i <;> rfl

/-- Only the target's sampled tables and the private sender tape are used
by the internal first reply. The receiver's private coins are irrelevant. -/
def SameTape (x y : FS.State P) : Prop := ofState x = ofState y ∧ x.s = y.s

omit [DecidableEq Sid] in
private theorem sender_tape (s : FS.State P) : SameTape (FS.senderStep s).2 s := by
  unfold FS.senderStep
  split
  · exact ⟨rfl,rfl⟩
  · split <;> exact ⟨rfl,rfl⟩
  · exact ⟨rfl,rfl⟩

omit [DecidableEq Sid] in
private theorem classical_tape (q : ClassicalQuery P) (s : FS.State P) :
    SameTape (classical q s).2 s := by
  cases q with
  | deliver i =>
    fin_cases i
    · exact sender_tape s
    · exact ⟨rfl,rfl⟩
  | read i => exact ⟨rfl,rfl⟩
  | inject i m =>
    fin_cases i
    · exact ⟨rfl,rfl⟩
    · exact sender_tape {s with fromReceiver := some m}

omit [DecidableEq Sid] in
private theorem party_invariant (i : Fin 2) (x : BatchInput P) (s : FS.State P) :
    SameTape (FS.party {1} i x s).2 s ∧ (FS.party {1} i x s).2.sender = s.sender := by
  unfold FS.party
  split
  · exact ⟨⟨rfl,rfl⟩,rfl⟩
  · split <;> split <;> exact ⟨⟨rfl,rfl⟩,rfl⟩

omit [DecidableEq Sid] in
private theorem sender_noTrigger (s : FS.State P)
    (hn : responseKeys s (.deliver 0) = none) :
    (FS.senderStep s).2.sender = s.sender := by
  rcases s with ⟨T,G,H,r,s,c,p,phase,sender,sent,out,inbox⟩
  cases inbox <;> try cases ‹FS.Message P› <;> cases sender <;> cases sent
  all_goals first | rfl | contradiction | cases p <;> rfl

omit [DecidableEq Sid] in
private theorem classical_noTrigger (q : ClassicalQuery P) (s : FS.State P)
    (hn : responseKeys s q.native = none) :
    (classical q s).2.sender = s.sender := by
  cases q with
  | deliver i =>
    fin_cases i
    · exact sender_noTrigger s hn
    · rfl
  | read i => rfl
  | inject i m =>
    fin_cases i
    · rfl
    · exact sender_noTrigger {s with fromReceiver := some m} hn

omit [DecidableEq Sid] in
theorem same_reply (s t : FS.State P) (h : SameTape s t) (K : P.Flight1) :
    reply s K (source s K).2 = reply t K (source t K).2 := by
  obtain ⟨ht,hs⟩ := h
  have hm := congrArg Tables.main ht
  have hb := congrArg Tables.bind ht
  have hf := congrArg Tables.first ht
  have hc := congrArg Tables.challenge ht
  change s.T = t.T at hm
  change s.bind = t.bind at hb
  change s.H.first = t.H.first at hf
  change s.H.challenge = t.H.challenge at hc
  simp only [reply, source, hm, hb, hf, hc, hs]

abbrev FullReg := Empty ⊕ ReceiverHybridReply.Reg

/-- Direct native FS classical scheduler and the shared public oracle.
The stack's empty registers are retained so both executions have exactly
the same physical register and wire placements. -/
abbrev native (L : Layout P Sid a b) (sid : Sid) (T : Sid → Tables P) (tape : FS.State P) :
    QMachine FullReg (fun _ : Empty => Empty) OracleSpec.empty
      (ExportsL P a b) (ExportsSpec P) where
  State := FS.State P
  init := pure (readTables tape (T sid))
  handle
    | .inl (.inl (i,x)) => fun s => pure (FS.party {1} i x s)
    | .inl (.inr q) => fun s => pure (classical q s)
    | .inr .eval => fun s => do
      WriteExecution.evalOn Function.Embedding.inr (xorGate (answer L {tables := T}))
      pure ((),s)

abbrev stacked (L : Layout P Sid a b) (sid : Sid) (T : Sid → Tables P) (tape : FS.State P) :=
  (context (pure (readTables tape (T sid)))).comp (honestCore L sid T tape)

private theorem stack_party (L : Layout P Sid a b) (sid : Sid) (T : Sid → Tables P)
    (tape s : FS.State P) (g : ReceiverHybridReply.Local P Sid) (i : Fin 2) (x : BatchInput P) :
    (((stacked L sid T tape).handle (.inl (.inl (i,x)))).run (s,g)) =
      pure ((FS.party {1} i x s).1, ((FS.party {1} i x s).2,g)) := rfl

private theorem stack_noTrigger (L : Layout P Sid a b) (sid : Sid) (T : Sid → Tables P)
    (tape s : FS.State P) (g : ReceiverHybridReply.Local P Sid) (q : ClassicalQuery P)
    (hk : responseKeys s q.native = none) :
    (((stacked L sid T tape).handle (.inl (.inr q))).run (s,g)) =
      pure ((classical q s).1, ((classical q s).2,g)) := by
  erw [QMachine.comp_handle_run_below]
  change _ <$> ((honestCore L sid T tape).below Empty
    (Function.Embedding.refl (FullReg ⊕ Empty))).runFrom (network a b q s) g = _
  rw [network_no_trigger a b q s hk, baseNetwork_classical, ProbOracleComp.simulate_pure]
  rfl

private theorem stack_trigger (L : Layout P Sid a b) (sid : Sid) (T : Sid → Tables P)
    (tape s : FS.State P) (ot : Unit × BatchState P) (g : State P Sid)
    (q : ClassicalQuery P) (K : P.Flight1) (hk : responseKeys s q.native = some K)
    (ht : SameTape s (readTables tape (T sid))) (hg : g.tables = T)
    (fresh : g.registered sid = none) (unused : g.spent sid = false) :
    let out := classical q s
    (((stacked L sid T tape).handle (.inl (.inr q))).run (s,ot,g)) =
      pure (out.1, (out.2,ot,{g with
        registered := Function.update g.registered sid (some .receiver),
        spent := Function.update g.spent sid true})) := by
  have ho : classical q s = recordReply s K (reply s K (source s K).2) := by
    have hq := record_native_reply q s K hk
    rw [baseNetwork_classical] at hq
    injection hq
  erw [QMachine.comp_handle_run_below]
  change _ <$> ((honestCore L sid T tape).below Empty
    (Function.Embedding.refl (FullReg ⊕ Empty))).runFrom (network a b q s) (ot,g) = _
  rw [network_trigger a b q s K hk]
  unfold keyCall
  erw [Machine.runFrom_bind, Machine.runFrom_query, QMachine.below_handle_inr]
  erw [honestCore_key L sid T tape K ot g hg fresh unused, ProbOracleComp.simulate_pure,
    pure_bind, Machine.runFrom_pure]
  simp only [ho, same_reply s _ ht K]
  rfl

private theorem stack_public (L : Layout P Sid a b) (sid : Sid) (T : Sid → Tables P)
    (tape s : FS.State P) (ot : Unit × BatchState P) (g : State P Sid) :
    (((stacked L sid T tape).handle (.inr .eval)).run (s,ot,g)) =
      (do
        WriteExecution.evalOn Function.Embedding.inr (xorGate (answer L g))
        pure ((),(s,ot,g))) := rfl

omit [DecidableEq Sid] in
private theorem classical_trigger (q : ClassicalQuery P) (s : FS.State P)
    (K : P.Flight1) (hk : responseKeys s q.native = some K) :
    classical q s = recordReply s K (reply s K (source s K).2) := by
  have hq := record_native_reply q s K hk
  rw [baseNetwork_classical] at hq
  injection hq

def Related (sid : Sid) (T : Sid → Tables P) (tape : FS.State P)
    (s : FS.State P) (t : FS.State P × ReceiverHybridReply.Local P Sid) : Prop :=
  s = t.1 ∧ SameTape s (readTables tape (T sid)) ∧ t.2.2.tables = T ∧
    (s.sender = none → t.2.2.registered sid = none ∧ t.2.2.spent sid = false)

/-- Exact agreement for the entire native honest schedule and the
setup-backed stack. The relation keeps the real FS state, the immutable
tape and shared bank, and the fact that the scope remains unused until the
first effective FS response. Arbitrary caller reference states are allowed. -/
theorem run_honest_stack {W Ref α : Type} [Wires W] [Fintype Ref] [DecidableEq Ref]
    (L : Layout P Sid a b) (sid : Sid) (T : Sid → Tables P) (tape : FS.State P)
    (Z : ProbOracleComp (QPorts W (ExportsL P a b) (ExportsSpec P)) α)
    (ρ : DeviceState (Wires.card W) Ref Unit) :
    (native L sid T tape).run Z ρ = (stacked L sid T tape).run Z ρ := by
  refine QMachine.run_eq_of_rel _ _ (Related sid T tape) ?_ ?_ Z ρ
  · rintro q s ⟨u,ot,g⟩ ⟨hs,ht,hg,hfresh⟩ V β e k₁ k₂ hk
    change s = u at hs
    subst u
    rcases q with (⟨i,x⟩ | q) | ⟨⟩
    · erw [stack_party L sid T tape s (ot,g) i x]
      change ProbOracleComp.simulate _ (pure (FS.party {1} i x s)) >>= k₁ = _
      simp only [ProbOracleComp.simulate_pure]
      obtain ⟨hh, hsender⟩ := party_invariant i x s
      apply hk
      exact ⟨rfl, ⟨hh.1.trans ht.1, hh.2.trans ht.2⟩, hg,
        fun h => hfresh (hsender.symm.trans h)⟩
    · cases h : responseKeys s q.native with
      | none =>
        rw [stack_noTrigger L sid T tape s (ot,g) q h]
        change ProbOracleComp.simulate _ (pure (classical q s)) >>= k₁ = _
        simp only [ProbOracleComp.simulate_pure]
        have hh := classical_tape q s
        have hsender := classical_noTrigger q s h
        apply hk
        exact ⟨rfl, ⟨hh.1.trans ht.1, hh.2.trans ht.2⟩, hg,
          fun e => hfresh (hsender.symm.trans e)⟩
      | some K =>
        have hn : s.sender = none := by
          cases hs : s.sender with
          | none => rfl
          | some prior =>
            rw [responseKeys_of_sent s prior hs] at h
            contradiction
        have hf := hfresh hn
        rw [stack_trigger L sid T tape s ot g q K h ht hg hf.1 hf.2]
        change ProbOracleComp.simulate _ (pure (classical q s)) >>= k₁ = _
        simp only [ProbOracleComp.simulate_pure]
        have hh := classical_tape q s
        apply hk
        refine ⟨rfl, ⟨hh.1.trans ht.1, hh.2.trans ht.2⟩, hg, ?_⟩
        intro hn
        change (classical q s).2.sender = none at hn
        rw [classical_trigger q s K h] at hn
        contradiction
    · rename_i p
      cases p
      erw [stack_public L sid T tape s ot g]
      change ProbOracleComp.simulate (wireMap e)
        (do
          WriteExecution.evalOn Function.Embedding.inr (xorGate (answer L {tables := T}))
          pure ((),s)) >>= k₁ = _
      rw [show answer L {tables := T} = answer L g by rw [← hg]; rfl]
      simp only [ProbOracleComp.simulate_bind, ProbOracleComp.simulate_pure, bind_assoc, pure_bind]
      apply bind_congr
      intro _
      exact hk () s (s,ot,g) ⟨rfl,ht,hg,hfresh⟩
  · let s := readTables tape (T sid)
    let g : State P Sid := {tables := T}
    refine ⟨PMF.pure (s,(s,((),({} : BatchState P)),g)), ?_, ?_, ?_⟩
    · intro t ht
      rw [PMF.mem_support_pure_iff] at ht
      subst t
      exact ⟨rfl, ⟨rfl,rfl⟩, rfl, fun _ => ⟨rfl,rfl⟩⟩
    · simp [native,s]
    · change (stacked L sid T tape).init.eval = _
      have hi : (stacked L sid T tape).init = pure (s,((),({} : BatchState P)),g) := rfl
      rw [hi]
      change PMF.pure _ = _
      rw [PMF.pure_map]
      rfl

omit [DecidableEq Sid] in
private theorem sender_receiverCoins (s : FS.State P) (r : RecvCoins P) :
    FS.senderStep {s with r} =
      Prod.map id (fun t => {t with r}) (FS.senderStep s) := by
  rcases s with ⟨T,G,H,old,s,c,p,phase,sender,sent,out,inbox⟩
  cases inbox <;> try cases ‹FS.Message P› <;> cases sender <;> cases sent
  all_goals first | rfl | cases p <;> rfl

omit [DecidableEq Sid] in
private theorem classical_receiverCoins (q : ClassicalQuery P) (s : FS.State P) (r : RecvCoins P) :
    classical q {s with r} = Prod.map id (fun t => {t with r}) (classical q s) := by
  cases q with
  | deliver i => fin_cases i <;> first | rfl | exact sender_receiverCoins _ _
  | read i => rfl
  | inject i m =>
    fin_cases i
    · rfl
    · exact sender_receiverCoins {s with fromReceiver := some m} r

omit [DecidableEq Sid] in
private theorem party_receiverCoins (i : Fin 2) (x : BatchInput P) (s : FS.State P)
    (r : RecvCoins P) :
    FS.party {1} i x {s with r} = Prod.map id (fun t => {t with r}) (FS.party {1} i x s) := by
  rcases s with ⟨T,G,H,old,s,c,p,phase,sender,sent,out,inbox⟩
  cases phase <;> unfold FS.party <;> split <;>
    first | rfl | (split <;> split)
  all_goals first
    | rfl
    | exact False.elim (‹(1 : Fin 2) ∉ ({1} : Finset (Fin 2))› (Finset.mem_singleton_self _))

omit [DecidableEq Sid] in
/-- In corruption set {1}, the genuine receiver-coin sample can be replaced
by arbitrary dummy coins. The sender's tape, shared tables and all
classical scheduling fields are kept. -/
theorem native_dummy_receiver {W Ref α : Type} [Wires W] [Fintype Ref] [DecidableEq Ref]
    (L : Layout P Sid a b) (sid : Sid) (T : Sid → Tables P) (tape : FS.State P)
    (r : RecvCoins P)
    (Z : ProbOracleComp (QPorts W (ExportsL P a b) (ExportsSpec P)) α)
    (ρ : DeviceState (Wires.card W) Ref Unit) :
    (native L sid T tape).run Z ρ = (native L sid T {tape with r}).run Z ρ := by
  refine QMachine.run_eq_of_map _ _ (fun (s : FS.State P) => {s with r}) ?_ ?_ Z ρ
  · simp [native,readTables]
  · rintro ((⟨i,x⟩ | q) | p) s
    · have h := party_receiverCoins i x s r
      change (fun x => (x.1, {x.2 with r})) <$> pure (FS.party {1} i x s) =
        pure (FS.party {1} i x {s with r})
      rw [h]
      rfl
    · have h := classical_receiverCoins q s r
      change (fun x => (x.1, {x.2 with r})) <$> pure (classical q s) =
        pure (classical q {s with r})
      rw [h]
      rfl
    · cases p
      rfl

/-- The canonical FS starting state from the target session's tables and
the two private coin draws. There is no pending input, message or reply. -/
def initialState (T : Tables P) (r : RecvCoins P) (s : SendCoins P) : FS.State P :=
  { T := T.main, bind := T.bind, H := ⟨T.first,T.challenge⟩, r, s }

section Initialization

variable [Nonempty P.Table] [Nonempty P.Seed] [Nonempty P.OutSeed]
  [Nonempty {Δ : P.L // P.π Δ = 1}] [Nonempty P.Salt] [Nonempty P.Offset] [Nonempty P.OutSalt]

omit [DecidableEq Sid] in
/-- The genuine initializer draws the four local tables and both party
tapes and passes the canonical empty-mailbox state to the native schedule. -/
theorem canonical_init (encS : ProbComp P.EncCoins) (keyS : ProbComp P.KeyCoins) (κ : ℕ) :
    (FS.protocol P encS keyS κ {1}).init = (do
      let (main, bind) ← RO.init P
      let first ← ProbComp.uniform (P.Flight1 → BitVec P.wb)
      let challenge ← ProbComp.uniform (FS.Digests P → P.Seed)
      let r ← recvCoinsS P keyS
      let s ← sendCoinsS P encS
      return initialState ⟨main, bind, first, challenge⟩ r s) := rfl

end Initialization

end EchoOT.BatchOT.Global.ReceiverFSFaithful
