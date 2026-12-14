import QromOT.Efficiency.Reduction.HonestTape
import QromOT.Efficiency.Reduction.Direct

namespace QromOT.BatchOT.Global.CertifiedFixed
open Cslib Cslib.Quantum Cslib.Crypto.Protocols.UC Cslib.Crypto.Protocols.UC.Quantum
open QromOT.BatchOTq QromOT.BatchOT.FS QromOT.BatchOT.FS.Seeded
open QromOT.BatchOTq.Compact.PassiveReduction
open AuthenticatedLayout AuthReceiverReplay SessionRouting CertifiedHash

set_option backward.isDefEq.respectTransparency false

variable {P : Params} {Sid : Type} [Session Sid] [DecidableEq Sid]

/-- Exact native target table after the passive controller's first activation.
Main patch matches the reduction and the FS patch matches its cached digest. -/
def honestPhaseTables (base : FixedTables.Tables P) (w : Writes P)
    (cache : PassiveReads.Small P) : FixedTables.Tables P :=
  { base with
    main := fun a => (w.main a).getD (base.main a)
    challenge := ChallengePatch.patched cache.hashes base.challenge }

omit [Session Sid] in
/-- The fixed seeded bank supplies the unpatched table, then the passive writes
and cached challenge are applied only at the target session. -/
noncomputable def honestWarmTables (sid : Sid) (base : FixedTables.Tables P)
    (foreign : Sid → FixedTables.Tables P) (w : Writes P)
    (cache : PassiveReads.Small P) : Sid → FixedTables.Tables P :=
  Function.update foreign sid (honestPhaseTables base w cache)

noncomputable def honestWarmAnswer (sid : Sid) (base : FixedTables.Tables P)
    (foreign : Sid → FixedTables.Tables P) (w : Writes P)
    (cache : PassiveReads.Small P) (replay : Cache P Sid) :
    Word (A P Sid) → Word (B P) :=
  answer (Programmable.answer (GlobalLayout.layout P Sid)
    {tables := honestWarmTables sid base foreign w cache}) replay

omit [Session Sid] in
theorem honestWarmTables_challenge (sid : Sid) (base : FixedTables.Tables P)
    (foreign : Sid → FixedTables.Tables P) (w : Writes P)
    (cache : PassiveReads.Small P) (h : cache.hashes = some (a,v)) :
    (honestWarmTables sid base foreign w cache sid).challenge a = v := by
  simp only [honestWarmTables, Function.update_self, honestPhaseTables, h,
    ChallengePatch.patched, ChallengePatch.write]
  simp

omit [Session Sid] in
theorem honestWarmTables_main (sid : Sid) (base : FixedTables.Tables P)
    (foreign : Sid → FixedTables.Tables P) (w : Writes P)
    (cache : PassiveReads.Small P) (a : P.Addr) :
    (honestWarmTables sid base foreign w cache sid).main a =
      (w.main a).getD (base.main a) := by
  simp only [honestWarmTables, Function.update_self, honestPhaseTables]

/-- Every warmed pair of target patches has the same physical one-query global
interpretation. The foreign replay correction is then applied on the same wires. -/
theorem honestWarmAnswer_evolve {Ref : Type} [Fintype Ref] [DecidableEq Ref]
    (sid : Sid) (base : FixedTables.Tables P)
    (foreign : Sid → FixedTables.Tables P) (w : Writes P)
    (cache : PassiveReads.Small P) (replay : Cache P Sid)
    {m : ℕ} (e : Scratch P Sid ↪ Fin m) (ρ : DeviceState m Ref Unit) :
    (ρ.evolve (place e (xorGate (Programmable.answer (GlobalLayout.layout P Sid)
        {tables := honestWarmTables sid base foreign w cache})))).evolve
      (place e (xorGate (correction replay))) =
    ρ.evolve (place e (xorGate (honestWarmAnswer sid base foreign w cache replay))) :=
  evolve_replay e _ replay ρ

/-- Foreign replay corrections do not depend on the cold/warm target transition
or either passive patch. Aliases are retained in original submission order. -/
theorem honestWarm_delta_foreign
    (sid : Sid) (base : FixedTables.Tables P)
    (foreign : Sid → FixedTables.Tables P) (w : Writes P)
    (cache : PassiveReads.Small P) (i : Sid) (hi : i ≠ sid)
    (batch : ProgrammableRO.Writes (Value (P := P))) :
    deltaBatch (Programmable.answer (GlobalLayout.layout P Sid)
      {tables := honestWarmTables sid base foreign w cache}) i batch =
    deltaBatch (Programmable.answer (GlobalLayout.layout P Sid) {tables := foreign}) i batch := by
  unfold deltaBatch
  apply List.map_congr_left
  intro entry _
  obtain ⟨x,v⟩ := entry
  have h : Programmable.answer (GlobalLayout.layout P Sid)
        {tables := honestWarmTables sid base foreign w cache} (encodeAddress i x) =
      Programmable.answer (GlobalLayout.layout P Sid) {tables := foreign} (encodeAddress i x) := by
    rw [← answer_native, ← answer_native]
    simp only [Quantum.ProgrammableRO.State.answer, Quantum.CompressedOracle.typedTableAnswer,
      decodeAddress_encode, Quantum.ProgrammableRO.State.lookup, ProgrammableRO.empty, Option.getD_none]
    rcases x with ⟨p,x⟩
    cases p <;> simp only [readTables, honestWarmTables, Function.update_of_ne hi]
  exact congrArg (fun old => (encodeAddress i x, old + encodeAnswer (Sid := Sid) x v)) h

end QromOT.BatchOT.Global.CertifiedFixed
