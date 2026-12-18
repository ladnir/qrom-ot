import QromOT.Grouped.Certified.HonestSlot.Tape
import QromOT.Grouped.Certified.Sender.DirectAux.Machine
import QromOT.Grouped.Certified.Seeded.HonestAux.Book

/-! # Spike S4: the machine of the honest book execution

On a fixed honest tape (X5t), the rest of the honest column test is one book execution
`fixedHonest E sid Y ρ fake t w = PublicRun.observeBook … = PublicRun.showBook T sid E Y ρ B F`,
with `F = mode fake (story T s k b v)`: the caller compiled against the *book* machine
`PublicRun.act F` (a deterministic function of the clock, `Action S (Clock P)`), the public
evaluation answering from `T` in session `sid` and from the ambient oracle state elsewhere, and
programming acting on the ambient state.

This file gives it as the run of an explicit closed endpoint, the honest analogue of X4d
(`Sender/Direct.lean`):

* `bookOn E O act x base` (generic in the classical action `act : Action S X`): state `X ×
  CacheList S Sid`, initial state `(x, [])`; classical calls are `act` (the cache unchanged);
  public evaluation is the XOR gate of `directReply E base cache`, programming `CacheList.program`
  — exactly the two public cases of X4d's `directOn`, so the gate and fetcher work of X4g/X4o
  applies unchanged.
* **`book_run`**: for every allowed caller (`E.allowed sid ∅ Y`), `(bookWith E act x (patchBase
  sid B T)).run Y ρ = closed (E.compile sid (fun _ => T) act Y x (Checkpoint.ambient sid B)) ρ`
  (via the model `bookModel act`, `from_classical` and `Implements.law`).
* `honestBook`: the book machine `PublicRun.act (mode fake (story T s k b v))` on the tape;
  `honestLazy`: W8's lazy machine `Lazy.lazyStep` (reads the reply and the one shown payload of
  `T` on demand, cache `(none, none)` initially) on the tape.
* **`fixedHonest_book`**, **`fixedHonest_lazy`**: `fixedHonest E sid Y ρ fake t w` is the run of
  `honestBook` resp. `honestLazy` at the challenge `challengeOf k w`, for every allowed caller.

The `E.allowed sid ∅ Y` hypothesis is the one of `honest_seeded_all` and of the sender's X4d
route (`Implements.law`): allowed writes never touch session `sid`, so the patched base table
`patchBase sid t.base T` plays the role of `answerAt sid T` of the compiled program.
-/
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1600000
set_option synthInstance.maxSize 4096

namespace QromOT.BatchOT.Grouped.Lattice.Certified.Direct
open Cslib Cslib.Quantum Cslib.Crypto.Protocols.UC Cslib.Crypto.Protocols.UC.Quantum
open Cslib.Crypto.Protocols.UC.Quantum.ProgrammableRO (State)
open QromOT.BatchOTq QromOT.BatchOT.Global QromOT.BatchOT.Grouped.Shape
open QromOT.BatchOT.Grouped.Shape.Encoding

variable {P : Params} {S : Shape P} {Sid : Type} [DecidableEq Sid]
  (E : S.Encoding Sid) (sid : Sid) {X : Type}

/-- **The book machine** for a classical action `act` from clock `x`, base table `base`, with
private register `O` (unused). -/
def bookOn (O : Type) (act : Action S X) (x : X) (base : Base S Sid) :
    QMachine O (fun _ : Empty => Empty) OracleSpec.empty E.XL (XR S Sid) where
  State := X × CacheList S Sid
  init := pure (x, [])
  handle
    | .inl i => fun (y, cache) => pure ((act i y).1, (act i y).2, cache)
    | .inr (_, .eval) => fun s => do
      WriteExecution.evalOn Function.Embedding.inr (xorGate (directReply E base s.2))
      pure ((), s)
    | .inr (c, .program ws) => fun (y, cache) =>
      let r := CacheList.program c ws cache
      pure (r.1, y, r.2)

/-- The book machine as an endpoint. -/
abbrev bookWith (act : Action S X) (x : X) (base : Base S Sid) : E.Endpoint :=
  bookOn E E.RealW act x base

/-- The same machine holding the whole oracle state. -/
def bookHeld (O : Type) (act : Action S X) (s₀ : X × State Sid S.Value) :
    QMachine O (fun _ : Empty => Empty) OracleSpec.empty E.XL (XR S Sid) where
  State := X × State Sid S.Value
  init := pure s₀
  handle
    | .inl i => fun (y, g) => pure ((act i y).1, (act i y).2, g)
    | .inr (_, .eval) => fun s => do
      WriteExecution.evalOn Function.Embedding.inr
        (xorGate (s.2.answer E.answer E.address.dec))
      pure ((), s)
    | .inr (c, .program ws) => fun (y, g) =>
      let b := g.program c ws
      pure (b.1, y, b.2)

/-- The classical model of the book machine. -/
def bookModel (act : Action S X) : Model S Sid (X × State Sid S.Value) where
  classical i s := PMF.pure ((act i s.1).1, (act i s.1).2, s.2)
  oracle s := s.2
  update s g := (s.1, g)

variable {W Ref α : Type} [Wires W] [Fintype Ref] [DecidableEq Ref]

theorem bookHeld_run (act : Action S X) (s₀ : X × State Sid S.Value) (Y : E.CallerProgram W α)
    (ρ : Device W Ref) :
    (bookHeld E E.RealW act s₀).run Y ρ = E.play (bookModel act) (PMF.pure s₀) Y ρ := by
  refine (from_classical E (bookHeld E E.RealW act s₀) (bookModel act) ?_ ?_ Y ρ).trans ?_
  · constructor <;> intros <;> rfl
  · rintro i e ⟨y, g⟩ d
    exact plain_reply E _ i e _ _ _ _ rfl
  · exact congrArg (fun μ => E.play (bookModel act) μ Y ρ) (ProbComp.eval_pure _)

/-- The list cache represents the oracle state, for any private register. -/
theorem book_held (O : Type) [Wires O] (act : Action S X) (x : X) (base : Base S Sid)
    (Y : E.CallerProgram W α) (ρ : Device W Ref) :
    (bookOn E O act x base).run Y ρ =
      (bookHeld E O act (x, CacheList.state base [])).run Y ρ := by
  refine QMachine.run_eq_of_map _ _
    (fun s : X × CacheList S Sid => (s.1, CacheList.state base s.2)) ?_ ?_ Y ρ
  · exact (ProbComp.eval_pure _).trans
      ((PMF.pure_map (fun s : X × CacheList S Sid => (s.1, CacheList.state base s.2))
        (x, [])).symm.trans (congrArg _ (ProbComp.eval_pure _).symm))
  · rintro (i | ⟨c, _ | ws⟩) ⟨y, cache⟩
    · exact map_pure _ _
    · change _ <$> (_ >>= fun _ => pure _) = _ >>= fun _ => pure _
      rw [map_bind]
      exact bind_congr fun _ => map_pure _ _
    · refine (map_pure _ _).trans ?_
      change pure ((CacheList.program c ws cache).1, y,
          CacheList.state base (CacheList.program c ws cache).2) =
        pure (((CacheList.state base cache).program c ws).1, y,
          ((CacheList.state base cache).program c ws).2)
      simp only [State.program, CacheList.state, CacheList.program_writes, Prod.map]
      rfl

/-- The book model implements the compiled book machine at table `T`, for allowed callers. -/
theorem book_implements (T : S.Table) (act : Action S X) :
    Implements sid ∅ (bookModel act) (fun _ => T) act
      (fun x m => m.1 = x ∧ localTable sid m.2 = T) := by
  constructor
  · exact fun _ _ h => h.2
  · rintro i x ⟨y, g⟩ ⟨hy, hg⟩
    change y = x at hy
    subst hy
    exact ⟨((act i y).2, g), rfl, ⟨rfl, hg⟩, ForeignEq.refl _ _⟩
  · exact fun c w _ m h ha => ⟨⟨h.1, (preserved sid ∅ m.2 c ha w).trans h.2⟩, rfl⟩

/-- **S4, generic form: the book machine runs the compiled book execution.** For every allowed
caller, the run of `bookWith` on the patched base table is the closed compiled program of the
classical action `act` at table `T` from the ambient state. -/
theorem book_run (T : S.Table) (act : Action S X) (x : X) (B : Base S Sid)
    (Y : E.CallerProgram W α) (ok : E.allowed sid ∅ Y) (ρ : Device W Ref) :
    (bookWith E act x (patchBase sid B T)).run Y ρ =
      closed (E.compile sid (fun _ => T) act Y x (Checkpoint.ambient sid B)) ρ := by
  rw [book_held, bookHeld_run]
  unfold play
  rw [PMF.pure_bind]
  exact (book_implements sid T act).law E Y ok x _ ⟨rfl, local_fresh _ _ _⟩ _
    (foreign_fresh _ _ _ _) ρ

end QromOT.BatchOT.Grouped.Lattice.Certified.Direct

/-! ## The honest tape -/

namespace QromOT.BatchOT.Grouped.Lattice.Certified
open Cslib Cslib.Quantum Cslib.Crypto Cslib.Crypto.Protocols.UC Cslib.Crypto.Protocols.UC.Quantum
open QromOT.BatchOTq QromOT.BatchOT.Grouped.Shape QromOT.BatchOT.Grouped.Shape.Encoding
open FS.Growing FS.Seeded Seeded FourWay Direct

variable {Sid : Type} [Global.Session Sid] [DecidableEq Sid] {k Q : ℕ}
  (E : (shape k).Encoding Sid) (sid : Sid)

/-- **The honest book machine** on tape `t` and challenge `ch`: the book `mode fake (story T s k
b v)` of the patched local table `T = t.honestTable ch`, on the base table `patchBase sid t.base
T`. -/
def honestBook (fake : Bool) (t : HonestTape Sid k Q) (ch : Switch.Challenge (shape k)) :
    E.Endpoint :=
  bookWith E (PublicRun.act (PublicRun.mode fake (PublicRun.story (t.honestTable ch) t.sender
      t.first t.receiver.choice t.receiver.matrix)))
    (.start none none) (patchBase sid t.base (t.honestTable ch))

/-- **The honest lazy machine** on tape `t` and challenge `ch`: W8's `Lazy.lazyStep` reading the
patched local table `T = t.honestTable ch` (the reply and the one shown payload, on demand), on
the base table `patchBase sid t.base T`. -/
def honestLazy (fake : Bool) (t : HonestTape Sid k Q) (ch : Switch.Challenge (shape k)) :
    E.Endpoint :=
  bookWith E (fun i z => val (t.honestTable ch)
      (Lazy.lazyStep t.sender t.first t.receiver.choice t.receiver.matrix fake i z))
    (.start none none, none, none) (patchBase sid t.base (t.honestTable ch))

variable {W Ref : Type} [Wires W] [Fintype Ref] [DecidableEq Ref]

/-- **S4: the fixed-tape honest test is the run of the book machine**, for every allowed caller. -/
theorem fixedHonest_book (Y : E.CallerProgram W Bool) (ρ : Device W Ref) (ok : E.allowed sid ∅ Y)
    (fake : Bool) (t : HonestTape Sid k Q) (w : List Bool) :
    fixedHonest E sid Y ρ fake t w = (honestBook E sid fake t (challengeOf k w)).run Y ρ :=
  (book_run E sid _ _ _ _ Y ok ρ).symm

/-- **S4, lazy form: the fixed-tape honest test is the run of the lazy machine**, for every
allowed caller. -/
theorem fixedHonest_lazy (Y : E.CallerProgram W Bool) (ρ : Device W Ref) (ok : E.allowed sid ∅ Y)
    (fake : Bool) (t : HonestTape Sid k Q) (w : List Bool) :
    fixedHonest E sid Y ρ fake t w = (honestLazy E sid fake t (challengeOf k w)).run Y ρ := by
  refine Eq.trans ?_ (book_run E sid _ _ _ _ Y ok ρ).symm
  exact congrArg (fun p => closed p ρ) (Lazy.book_lazy _ _ _ _ _ _ E sid Y _ _)

end QromOT.BatchOT.Grouped.Lattice.Certified
