import EchoOT.BatchOT.Global.AuthenticatedLayout

/-! # The initial joint law and effective table of the authenticated OT oracle

The four OT domains are sampled as whole functions, jointly across all sessions.
The equivalence below changes coordinates once, before the first activation.
The effective table also incorporates the current cache after any later writes.
-/

noncomputable section
namespace EchoOT.BatchOT.Global.AuthenticatedLayout
open Cslib Cslib.Probability Cslib.Crypto.Protocols.UC
open EchoOT.BatchOTq

variable {P : Params} {Sid : Type}

/-- Split a typed table into the four native OT hash functions for each session. -/
def unpack (f : (p : Sid × Key P) → Value p.2) (s : Sid) : FixedTables.Tables P :=
  ⟨fun x => f (s, ⟨.main, x⟩), fun x => f (s, ⟨.bind, x⟩),
    fun x => f (s, ⟨.first, x⟩), fun x => f (s, ⟨.challenge, x⟩)⟩

@[simp] theorem read_unpack (f : (p : Sid × Key P) → Value p.2) :
    readTables (unpack f) = f := by
  funext ⟨s,h,x⟩
  cases h <;> rfl

@[simp] theorem unpack_read (t : Sid → FixedTables.Tables P) :
    unpack (readTables t) = t := by
  funext s
  rfl

private abbrev Bank (P : Params) (Sid : Type) :=
  (Sid → P.Table) × (Sid → P.BindTable) × (Sid → P.Flight1 → BitVec P.wb) ×
    (Sid → FS.Digests P → P.Seed)

private def bankEquiv (P : Params) (Sid : Type) :
    Bank P Sid ≃ ((p : Sid × Key P) → Value p.2) where
  toFun t := readTables (fun s => ⟨t.1 s,t.2.1 s,t.2.2.1 s,t.2.2.2 s⟩)
  invFun f := (fun s => (unpack f s).main, fun s => (unpack f s).bind,
    fun s => (unpack f s).first, fun s => (unpack f s).challenge)
  left_inv _ := rfl
  right_inv f := read_unpack f

/-- Even programmed cells give the native XOR gate on the entire address space.
No assumption is made about the history that created the cache. -/
theorem answer_lookup [Session Sid] (st : Quantum.ProgrammableRO.State Sid (Value (P := P))) :
    st.answer (encodeAnswer (Sid := Sid)) decodeAddress =
      Programmable.answer (GlobalLayout.layout P Sid) {tables := unpack st.lookup} := by
  rw [← answer_native]
  simp only [Quantum.ProgrammableRO.State.answer, read_unpack]
  rfl

variable [Session Sid] [d : DecidableEq Sid] [Nonempty P.Table] [Nonempty P.Seed]

set_option synthInstance.maxSize 4096 in
/-- Sampling the typed global function is exactly four independent draws. -/
theorem uniform_bank :
    (Programmable.independentTables P Sid).eval.map readTables =
      Cslib.Probability.PMF.uniformOfFintype ((p : Sid × Key P) → Value p.2) := by
  classical
  rw [← Cslib.Probability.PMF.uniformOfFintype_map_equiv (bankEquiv P Sid)]
  unfold Bank
  simp only [Programmable.independentTables, ProbComp.eval_bind, ProbComp.eval_pure,
    ProbComp.eval_uniform, ← Cslib.Probability.PMF.uniformOfFintype_prod, PMF.map,
    PMF.bind_bind, PMF.pure_bind, Function.comp_def]
  cases Subsingleton.elim (Classical.typeDecidableEq Sid) d
  rfl

/-- The native resource starts with exactly the OT bank and an empty write cache. -/
theorem native_init (P : Params) (Sid : Type) [Session Sid] [DecidableEq Sid]
    [Nonempty P.Table] [Nonempty P.Seed] (κ : ℕ) :
    (nativeSetup P Sid κ).init.eval =
      (Programmable.independentTables P Sid).eval.map fun t =>
        Quantum.ProgrammableRO.State.mk (readTables t) ProgrammableRO.empty := by
  change ((fun t => Quantum.ProgrammableRO.State.mk t ProgrammableRO.empty) <$>
    ProbComp.uniform ((p : Sid × Key P) → Value p.2)).eval = _
  rw [ProbComp.eval_map, ProbComp.eval_uniform, ← uniform_bank, PMF.map_comp]
  rfl

end EchoOT.BatchOT.Global.AuthenticatedLayout
