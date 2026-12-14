import QromOT.Efficiency.Reduction.StampedCache
import QromOT.Efficiency.Oracle.Hash.ReplayCompile
import QromOT.Security.FiatShamir.Key.Inline

namespace QromOT.BatchOT.Global.CertifiedFixed
open Cslib Cslib.Quantum Cslib.Crypto Cslib.Crypto.Protocols.UC Cslib.Crypto.Protocols.UC.Quantum
open QromOT.BatchOTq QromOT.BatchOT.FS QromOT.BatchOT.FS.KeyMemory
open AuthenticatedLayout AuthReceiverReplay SessionRouting CertifiedHash
open AuthReceiverReplayCaller (LocalL LocalR)
open Cslib.Crypto.Protocols.UC.GlobalPort (Stamped Caller)
open Cslib.Crypto.Protocols.UC.ProgrammableRO (Position Writes)

set_option backward.isDefEq.respectTransparency false

variable {P : Params} {Sid : Type} [Session Sid] [DecidableEq Sid] {s : ℕ}

abbrev DirectState (P : Params) (Sid : Type) [Session Sid] :=
  (Coins P × Memory P) × Cache P Sid

/-- The key challenge fixes the setup rows and target first-flight addresses.
The foreign deck stays fixed; subsequent stamped writes use the replay cache. -/
noncomputable def directTables (sidCode : Sid ↪ BitString s) (C : Codecs P)
    (sid : Sid) {k : Bool → ℕ} (seeds : DomainSeed sidCode C k)
    (ch : CorruptSender.Lattice.Challenge P) (d : Coins P) : Sid → FixedTables.Tables P :=
  let base := targetTable sidCode C seeds
  Function.update (unpack (ForeignSeed.table (foreign sidCode C) (foreignSeedOf sidCode C seeds)))
    sid {base with main := d.table ch base.main}

noncomputable def directBase (sidCode : Sid ↪ BitString s) (C : Codecs P)
    (sid : Sid) {k : Bool → ℕ} (seeds : DomainSeed sidCode C k)
    (ch : CorruptSender.Lattice.Challenge P) (d : Coins P) :
    Word (A P Sid) → Word (B P) :=
  Programmable.answer (GlobalLayout.layout P Sid) {tables := directTables sidCode C sid seeds ch d}

omit [Session Sid] in
/-- On a decoded target main address, the native reply uses the actual
key-controller write, including its chosen-branch and first-flight overwrites. -/
theorem directTables_target_main (sidCode : Sid ↪ BitString s) (C : Codecs P)
    (sid : Sid) {k : Bool → ℕ} (seeds : DomainSeed sidCode C k)
    (ch : CorruptSender.Lattice.Challenge P) (d : Coins P) (x : P.Addr) :
    (directTables sidCode C sid seeds ch d sid).main x =
      (d.write ch x).getD ((targetTable sidCode C seeds).main x) := by
  simp only [directTables, Function.update_self, Coins.table_eq]

/-- The cache correction is the only dynamic addition to the public eval.
The private target patch is already folded into `directBase`. -/
noncomputable def directReply (sidCode : Sid ↪ BitString s) (C : Codecs P)
    (sid : Sid) {k : Bool → ℕ} (seeds : DomainSeed sidCode C k)
    (ch : CorruptSender.Lattice.Challenge P) (state : DirectState P Sid) :
    Word (A P Sid) → Word (B P) :=
  answer (directBase sidCode C sid seeds ch state.1.1) state.2

/-- An authenticated foreign update prepends exactly its original-bank
corrections. A repeated address therefore shadows every older row. -/
noncomputable def directProgram (t : Sid) (base : Word (A P Sid) → Word (B P))
    (c : Caller (Position Sid 2)) (w : Writes (Value (P := P))) (cache : Cache P Sid) :
    Bool × Cache P Sid :=
  match c with
  | .component ⟨sid, none⟩ =>
    if sid = t then (false, cache) else (true, deltaBatch base sid w ++ cache)
  | _ => (false, cache)

private def viewAt (tables : FixedTables.Tables P) (m : Memory P) : View P :=
  ((tables.main, tables.bind), ⟨tables.first, tables.challenge⟩, m)

variable [Nonempty P.Seed] [Nonempty P.OutSeed]

/-- One global XOR on the lent public address and answer wires. Party and network
activations use the exact KeyMemory transitions and leave the replay cache intact. -/
noncomputable def senderDirectMachine (sidCode : Sid ↪ BitString s) (C : Codecs P)
    (sid : Sid) (keyS : ProbComp P.KeyCoins) {k : Bool → ℕ} (seeds : DomainSeed sidCode C k)
    (ch : CorruptSender.Lattice.Challenge P) (κ : ℕ) :
    QMachine Empty (fun _ : Empty => Empty) OracleSpec.empty
      (Sum.elim (LocalL P κ) (Stamped (Position Sid 2) (SetupL P Sid 0)))
        (LocalR P ⊕ₒ Stamped (Position Sid 2) (SetupR P)) where
  State := DirectState P Sid
  init := (fun d => ((d,d.initial), [])) <$> Coins.sample keyS
  handle
    | .inl (.inl (i,x)) => fun ((d,m), cache) =>
      let r := partyCall i x m
      pure (r.1, (d,r.2), cache)
    | .inl (.inr (.inl _)) => fun st => pure (.inl none, st)
    | .inl (.inr (.inr q)) => fun ((d,m), cache) =>
      let v := viewAt (directTables sidCode C sid seeds ch d sid) m
      let r := advance v (ReceiverPublicCaller.toClassical q).native
      pure (.inr r.1, (d,r.2), cache)
    | .inr (_, .eval) => fun st => do
      WriteExecution.evalOn Function.Embedding.inr
        (xorGate (directReply sidCode C sid seeds ch st))
      pure ((), st)
    | .inr (c, .program w) => fun ((d,m), cache) =>
      let r := directProgram sid (directBase sidCode C sid seeds ch d) c w cache
      pure (r.1, (d,m), r.2)

theorem senderDirect_program (sidCode : Sid ↪ BitString s) (C : Codecs P)
    (sid : Sid) (keyS : ProbComp P.KeyCoins) {k : Bool → ℕ} (seeds : DomainSeed sidCode C k)
    (ch : CorruptSender.Lattice.Challenge P) (κ : ℕ) (c : Caller (Position Sid 2))
    (w : Writes (Value (P := P))) (st : DirectState P Sid) :
    ((senderDirectMachine sidCode C sid keyS seeds ch κ).handle (.inr (c, .program w))).run st =
      let r := directProgram sid (directBase sidCode C sid seeds ch st.1.1) c w st.2
      pure (r.1, st.1, r.2) := by
  obtain ⟨⟨d,m⟩,cache⟩ := st
  rfl

omit [Nonempty P.Seed] [Nonempty P.OutSeed] in
/-- The correction reads the fixed foreign deck even if the target table is
patched and the key controller has advanced. -/
theorem directBase_foreign (sidCode : Sid ↪ BitString s) (C : Codecs P)
    (sid : Sid) {k : Bool → ℕ} (seeds : DomainSeed sidCode C k)
    (ch : CorruptSender.Lattice.Challenge P) (d : Coins P)
    (owner : Sid) (h : owner ≠ sid) (x : Key P) :
    directBase sidCode C sid seeds ch d (encodeAddress owner x) =
      encodeAnswer (Sid := Sid) x (ForeignSeed.table (foreign sidCode C)
        (foreignSeedOf sidCode C seeds) (owner,x)) := by
  unfold directBase
  rw [← answer_native]
  simp only [Quantum.ProgrammableRO.State.answer, Quantum.CompressedOracle.typedTableAnswer,
    decodeAddress_encode, Quantum.ProgrammableRO.State.lookup, ProgrammableRO.empty, Option.getD_none]
  rcases x with ⟨p,x⟩
  cases p <;> simp only [readTables, directTables, Function.update_of_ne h, unpack]

theorem senderDirect_foreign_write (sidCode : Sid ↪ BitString s) (C : Codecs P)
    (sid : Sid) (keyS : ProbComp P.KeyCoins) {k : Bool → ℕ} (seeds : DomainSeed sidCode C k)
    (ch : CorruptSender.Lattice.Challenge P) (κ : ℕ) (owner : Sid)
    (h : owner ≠ sid) (w : Writes (Value (P := P))) (st : DirectState P Sid) :
    ((senderDirectMachine sidCode C sid keyS seeds ch κ).handle
      (.inr (.component ⟨owner,none⟩, .program w))).run st =
      pure (true, st.1, (w.map fun ⟨x,v⟩ =>
        (encodeAddress owner x, encodeAnswer (Sid := Sid) x
          (ForeignSeed.table (foreign sidCode C) (foreignSeedOf sidCode C seeds) (owner,x)) +
            encodeAnswer (Sid := Sid) x v)) ++ st.2) := by
  rw [senderDirect_program]
  simp only [directProgram, ite_eq_right h, deltaBatch]
  apply congrArg (fun xs => pure (true, st.1, xs ++ st.2))
  apply List.map_congr_left
  intro q _
  obtain ⟨x,v⟩ := q
  rw [directBase_foreign _ _ _ _ _ _ owner h]

end QromOT.BatchOT.Global.CertifiedFixed
