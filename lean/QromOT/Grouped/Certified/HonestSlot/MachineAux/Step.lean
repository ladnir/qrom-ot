import QromOT.Grouped.Certified.Seeded.HonestAux.Lazy
import QromOT.Grouped.Certified.Seeded.HonestAux.Compile

/-! # X5m1 (step): the lazy book step as a pure function of the two read values

W8's lazy book step `Lazy.lazyStep s k b v fake i z` is a read program. At a table `T` its value
`val T (lazyStep …)` uses the table only through two read programs:

* the reply `Reads.reply s k` (round 2), read once and kept in the lazy cache;
* the payload `Reads.payload s M δ u` (round 4) at the shown choice and pairs, read once.

This file makes that explicit (generic in the shape `S`; no concrete `k`):

* `answerWith s k b v fake r pay a c`: `Lazy.lazyAnswer` with the reply value `r` and the payload
  function `pay` (the cached reply `c.1` wins over `r`, as in `getReply`).
* `stepWith s k b v fake r pay i z`: `Lazy.lazyStep` with the same two inputs; it is a pure
  function of the clock and lazy cache.
* **`val_lazyStep`**: `val T (lazyStep s k b v fake i z) = stepWith s k b v fake (val T (Reads.reply
  s k)) (fun M δ u => val T (Reads.payload s M δ u)) i z`.

The classical (party, control) steps read nothing (`stepWith_party`, `stepWith_control`); a network
step needs the reply value and, at most once, one payload value (`stepWith_network`). The machine
obtains both values from the compiled programs (`MachineAux/Programs.lean`).
-/
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1600000
set_option synthInstance.maxSize 4096
namespace QromOT.BatchOT.Grouped.Lattice.Certified.HonestSlotMachine
open Cslib Cslib.Quantum Cslib.Crypto.Protocols.UC
open QromOT.BatchOT.Grouped.Shape QromOT.BatchOT.Grouped.Shape.Encoding
open QromOT.BatchOT.Grouped.Shape.Encoding.PublicRun
open QromOT.BatchOTq
open QromOT.BatchOT.Grouped.Lattice.Certified.Seeded
open QromOT.BatchOT.Grouped.Lattice.Certified.Seeded.Lazy

variable {P : Params} {S : Shape P} (s : S.Sender) (k : S.First) (b : S.G → S.A) (v : P.OutSeed)
  (fake : Bool)

/-- **The lazy answer from the two read values**: the reply value `r` (unless one is cached) and
the payload function `pay`. -/
def answerWith (r : S.Response × P.L) (pay : P.Pairs → P.L → Correction P → Payload P) :
    Ask P → Cache S → Option S.Message × Cache S
  | .none, c => (none, c)
  | .key, c => (some (.keys k), c)
  | .response, (c, p) => (some (.response (c.getD r).1), (some (c.getD r), p))
  | .third σ, (c, p) =>
      (some (.correction (corr s b v (c.getD r).2 (pick fake σ 0).1)), (some (c.getD r), p))
  | .last _ _, (c, some y) => (some (.payload y), (c, some y))
  | .last σ M, (c, none) =>
      (some (.payload (pay (pick fake σ M).2 (c.getD r).2
          (corr s b v (c.getD r).2 (pick fake σ M).1))),
        (some (c.getD r), some (pay (pick fake σ M).2 (c.getD r).2
          (corr s b v (c.getD r).2 (pick fake σ M).1))))

/-- **The lazy step from the two read values.** -/
def stepWith (r : S.Response × P.L) (pay : P.Pairs → P.L → Correction P → Payload P) :
    (i : _) → Clock P × Cache S → CR S i × (Clock P × Cache S)
  | .inl (j, u), (x, c) => let y := inputStep j u x.ideal; (y.1, (accept y.2 x, c))
  | .inr (.inl _), z => (.inl none, z)
  | .inr (.inr q), (x, c) =>
      (.inr (answerWith s k b v fake r pay (ask q x) c).1,
        (tick q x, (answerWith s k b v fake r pay (ask q x) c).2))

section Steps
variable (r : S.Response × P.L) (pay : P.Pairs → P.L → Correction P → Payload P)

theorem stepWith_party (j : Fin 2) (u : BatchInput P) (x : Clock P) (c : Cache S) :
    stepWith s k b v fake r pay (.inl (j, u)) (x, c) =
      ((inputStep j u x.ideal).1, (accept (inputStep j u x.ideal).2 x, c)) := rfl

theorem stepWith_control (e : _) (z : Clock P × Cache S) :
    stepWith s k b v fake r pay (.inr (.inl e)) z = (.inl none, z) := rfl

theorem stepWith_network (q : S.Schedule) (x : Clock P) (c : Cache S) :
    stepWith s k b v fake r pay (.inr (.inr q)) (x, c) =
      (.inr (answerWith s k b v fake r pay (ask q x) c).1,
        (tick q x, (answerWith s k b v fake r pay (ask q x) c).2)) := rfl

end Steps

/-! ### The value of the lazy step -/

variable [LocalCodec S.codec] (T : S.Table)

theorem val_getReply (c : Option (S.Response × P.L)) :
    val T (getReply s k c) = c.getD (val T (Reads.reply s k)) := by
  cases c <;> rfl

/-- **The lazy answer at a table** is `answerWith` of the table's reply and payloads. -/
theorem val_lazyAnswer (a : Ask P) (c : Cache S) :
    val T (lazyAnswer s k b v fake a c) =
      answerWith s k b v fake (val T (Reads.reply s k))
        (fun M δ u => val T (Reads.payload s M δ u)) a c := by
  rcases c with ⟨c, p⟩
  cases a with
  | none => rfl
  | key => rfl
  | response =>
    simp only [lazyAnswer, val_bind, val_getReply]
    rfl
  | third σ =>
    simp only [lazyAnswer, val_bind, val_getReply]
    rfl
  | last σ M =>
    cases p with
    | some y => rfl
    | none =>
      simp only [lazyAnswer, val_bind, val_getReply]
      rfl

/-- **The lazy step at a table** is `stepWith` of the table's reply and payloads. -/
theorem val_lazyStep (i : _) (z : Clock P × Cache S) :
    val T (lazyStep s k b v fake i z) =
      stepWith s k b v fake (val T (Reads.reply s k))
        (fun M δ u => val T (Reads.payload s M δ u)) i z := by
  rcases z with ⟨x, c⟩
  rcases i with ⟨j, u⟩ | e | q
  · rfl
  · rfl
  · simp only [lazyStep, val_bind, val_lazyAnswer]
    rfl

end QromOT.BatchOT.Grouped.Lattice.Certified.HonestSlotMachine
