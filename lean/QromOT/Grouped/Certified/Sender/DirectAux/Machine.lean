import QromOT.Grouped.Certified.Sender.DirectAux.Cache

/-! # X4d: the direct machine for a fixed table

For a fixed base table `base` (every session's answers, before any write) and an initial memory
`m`, `directWith E sid C base m` is a closed endpoint whose run is the plain real run of
`plainReal sid C S` from `(m, ⟨base, empty⟩)`. Its state is the memory of both parties and the
programmed cache (`CacheList S Sid`, a list); the base table is a parameter of the machine. The five
cases of the handle are the kernel cases of `World.kernel` for `plainReal`:

* party `(i, x)`: `party C i x`, cache unchanged;
* control without a schedule: reply `.inl none`, nothing changes;
* network `q`: `networkAt (directTable sid base cache) C q`, cache unchanged;
* eval: one XOR gate of `directReply E base cache` on the lent wires;
* program `(c, ws)`: `CacheList.program c ws`, memory unchanged.

`directTable` and `directReply` are the only places where the table enters: a word machine
reads `directTable` through a fetcher (X4o) and replaces the gate of `directReply` by a clean
circuit (X4g).

The proof goes through `heldWith`, the same machine with the whole oracle state
(`State Sid S.Value`) in its state: `from_classical` gives its run, and `run_eq_of_map` along
`CacheList.state base` moves it to the list cache.
-/

noncomputable section
namespace QromOT.BatchOT.Grouped.Lattice.Certified.Direct

open Cslib Cslib.Quantum Cslib.Crypto.Protocols.UC Cslib.Crypto.Protocols.UC.Quantum
open Cslib.Crypto.Protocols.UC.Quantum.ProgrammableRO (State)
open QromOT.BatchOTq QromOT.BatchOT.Global QromOT.BatchOT.Grouped.Shape
open QromOT.BatchOT.Grouped.Shape.Encoding
set_option synthInstance.maxSize 2400
set_option maxHeartbeats 1300000

variable {P : Params} {S : Shape P} {Sid : Type} [DecidableEq Sid]
  (E : S.Encoding Sid) (sid : Sid) (C : Finset (Fin 2))

/-- **The local table of the run**: session `sid` of the base table, overwritten by the newest
cached write. -/
def directTable (base : Base S Sid) (cache : CacheList S Sid) : S.Table :=
  fun x => CacheList.lookup base cache (sid, x)

/-- **The public answer function**: on a decoded address `(j, x)`, the code of the newest
cached write, else of the base table; zero on an undecodable address. -/
def directReply (base : Base S Sid) (cache : CacheList S Sid) :
    (Fin E.address.width → Bool) → Fin E.width → Bool :=
  (CacheList.state base cache).answer E.answer E.address.dec

theorem directTable_eq (base : Base S Sid) (cache : CacheList S Sid) :
    directTable sid base cache = localTable sid (CacheList.state base cache) := rfl

theorem directReply_some (base : Base S Sid) (cache : CacheList S Sid)
    {u : Fin E.address.width → Bool} {p : Sid × S.Address} (h : E.address.dec u = some p) :
    directReply E base cache u = E.answer p.2 (CacheList.lookup base cache p) :=
  State.answer_some _ _ h

theorem directReply_none (base : Base S Sid) (cache : CacheList S Sid)
    {u : Fin E.address.width → Bool} (h : E.address.dec u = none) :
    directReply E base cache u = 0 := by
  simp only [directReply, State.answer, Quantum.CompressedOracle.typedTableAnswer, h]
  rfl

/-- The direct machine with private register `O` (unused: the gate acts on the lent wires). -/
def directOn (O : Type) (base : Base S Sid) (m : S.Memory) :
    QMachine O (fun _ : Empty => Empty) OracleSpec.empty E.XL (XR S Sid) where
  State := S.Memory × CacheList S Sid
  init := pure (m, [])
  handle
    | .inl (.inl (i, x)) => fun (st, cache) =>
      let y := party C i x st
      pure (y.1, y.2, cache)
    | .inl (.inr (.inl _)) => fun s => pure (.inl none, s)
    | .inl (.inr (.inr q)) => fun (st, cache) =>
      let y := networkAt (directTable sid base cache) C q st
      pure (.inr y.1, y.2, cache)
    | .inr (_, .eval) => fun s => do
      WriteExecution.evalOn Function.Embedding.inr (xorGate (directReply E base s.2))
      pure ((), s)
    | .inr (c, .program ws) => fun (st, cache) =>
      let r := CacheList.program c ws cache
      pure (r.1, st, r.2)

/-- **The direct machine** for base table `base` and initial memory `m`, as an endpoint. -/
abbrev directWith (base : Base S Sid) (m : S.Memory) : E.Endpoint :=
  directOn E sid C E.RealW base m

/-- **The direct machine without a private register**, the form compared with a clean gate
machine by `CertifiedGate.run_pad` (`DirectAux/Bare.lean`). -/
abbrev directBare (base : Base S Sid) (m : S.Memory) :
    QMachine Empty (fun _ : Empty => Empty) OracleSpec.empty E.XL (XR S Sid) :=
  directOn E sid C Empty base m

/-! ### The cases of the handle -/

section Cases
variable (O : Type) (base : Base S Sid) (m : S.Memory) (st : S.Memory) (cache : CacheList S Sid)

theorem directOn_party (i : Fin 2) (x : BatchInput P) :
    ((directOn E sid C O base m).handle (.inl (.inl (i, x)))).run (st, cache) =
      pure ((party C i x st).1, (party C i x st).2, cache) := rfl

theorem directOn_network (q : S.Schedule) :
    ((directOn E sid C O base m).handle (.inl (.inr (.inr q)))).run (st, cache) =
      pure (.inr (networkAt (directTable sid base cache) C q st).1,
        (networkAt (directTable sid base cache) C q st).2, cache) := rfl

theorem directOn_eval (c : GlobalPort.Caller (ProgrammableRO.Position Sid 2)) :
    ((directOn E sid C O base m).handle (.inr (c, .eval))).run (st, cache) = (do
      WriteExecution.evalOn Function.Embedding.inr (xorGate (directReply E base cache))
      return ((), st, cache)) := rfl

theorem directOn_program (c : GlobalPort.Caller (ProgrammableRO.Position Sid 2))
    (ws : ProgrammableRO.Writes S.Value) :
    ((directOn E sid C O base m).handle (.inr (c, .program ws))).run (st, cache) =
      pure ((CacheList.program c ws cache).1, st, (CacheList.program c ws cache).2) := rfl

end Cases

/-- The same machine holding the whole oracle state. -/
def heldOn (O : Type) (s₀ : S.Memory × State Sid S.Value) :
    QMachine O (fun _ : Empty => Empty) OracleSpec.empty E.XL (XR S Sid) where
  State := S.Memory × State Sid S.Value
  init := pure s₀
  handle
    | .inl (.inl (i, x)) => fun (st, g) =>
      let y := party C i x st
      pure (y.1, y.2, g)
    | .inl (.inr (.inl _)) => fun s => pure (.inl none, s)
    | .inl (.inr (.inr q)) => fun (st, g) =>
      let y := networkAt (localTable sid g) C q st
      pure (.inr y.1, y.2, g)
    | .inr (_, .eval) => fun s => do
      WriteExecution.evalOn Function.Embedding.inr
        (xorGate (s.2.answer E.answer E.address.dec))
      pure ((), s)
    | .inr (c, .program ws) => fun (st, g) =>
      let b := g.program c ws
      pure (b.1, st, b.2)

variable {W Ref α : Type} [Wires W] [Fintype Ref] [DecidableEq Ref]

theorem held_run (s₀ : S.Memory × State Sid S.Value) (Y : E.CallerProgram W α)
    (ρ : Device W Ref) :
    (heldOn E sid C E.RealW s₀).run Y ρ = E.play (plainReal sid C S) (PMF.pure s₀) Y ρ := by
  refine (from_classical E (heldOn E sid C E.RealW s₀) (plainReal sid C S) ?_ ?_ Y ρ).trans ?_
  · constructor <;> intros <;> rfl
  · rintro (⟨i, x⟩ | ⟨i, x⟩ | q) e ⟨mem, g⟩ d
    all_goals
      change _ = (PMF.pure _).map _
      apply plain_reply
      rfl
  · exact congrArg (fun μ => E.play (plainReal sid C S) μ Y ρ) (ProbComp.eval_pure _)

/-- The list cache represents the oracle state, for any private register. -/
theorem direct_held (O : Type) [Wires O] (base : Base S Sid) (m : S.Memory)
    (Y : E.CallerProgram W α) (ρ : Device W Ref) :
    (directOn E sid C O base m).run Y ρ =
      (heldOn E sid C O (m, CacheList.state base [])).run Y ρ := by
  refine QMachine.run_eq_of_map _ _
    (fun s : S.Memory × CacheList S Sid => (s.1, CacheList.state base s.2)) ?_ ?_ Y ρ
  · exact (ProbComp.eval_pure _).trans
      ((PMF.pure_map (fun s : S.Memory × CacheList S Sid => (s.1, CacheList.state base s.2))
        (m, [])).symm.trans (congrArg _ (ProbComp.eval_pure _).symm))
  · rintro ((⟨i, x⟩ | _ | q) | ⟨c, _ | ws⟩) ⟨st, cache⟩
    · exact map_pure _ _
    · exact map_pure _ _
    · exact map_pure _ _
    · change _ <$> (_ >>= fun _ => pure _) = _ >>= fun _ => pure _
      rw [map_bind]
      exact bind_congr fun _ => map_pure _ _
    · refine (map_pure _ _).trans ?_
      change pure ((CacheList.program c ws cache).1, st,
          CacheList.state base (CacheList.program c ws cache).2) =
        pure (((CacheList.state base cache).program c ws).1, st,
          ((CacheList.state base cache).program c ws).2)
      simp only [State.program, CacheList.state, CacheList.program_writes, Prod.map]
      rfl

/-- **X4d, generic form: the direct machine runs the plain real experiment.** For every base
table, initial memory and caller, the run of `directWith` is the plain real run from the memory
and the oracle state with that base table and no writes. -/
theorem direct_run (base : Base S Sid) (m : S.Memory) (Y : E.CallerProgram W α)
    (ρ : Device W Ref) :
    E.play (plainReal sid C S) (PMF.pure (m, CacheList.state base [])) Y ρ =
      (directWith E sid C base m).run Y ρ :=
  ((direct_held E sid C E.RealW base m Y ρ).trans (held_run E sid C _ Y ρ)).symm

/-- **X4d at a fresh state**: the plain real run from `fresh sid B T` is the direct machine
on the patched base table `patchBase sid B T`. -/
theorem play_fresh (B : Base S Sid) (T : S.Table) (m : S.Memory) (Y : E.CallerProgram W α)
    (ρ : Device W Ref) :
    E.play (plainReal sid C S) (PMF.pure (m, fresh sid B T)) Y ρ =
      (directWith E sid C (patchBase sid B T) m).run Y ρ :=
  direct_run E sid C _ m Y ρ

end QromOT.BatchOT.Grouped.Lattice.Certified.Direct
