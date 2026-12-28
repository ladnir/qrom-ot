import QromOT.Grouped.Certified.Seeded.HonestAux.Lazy
import QromOT.Grouped.Certified.Seeded.HonestAux.Compile

/-! # The book execution is table-local

`book_lazy`: at a fixed table `T`, the book machine `PublicRun.act (mode fake (story T s k b v))`
and the lazy machine `Lazy.lazyStep` (read at `T`) give the same compiled program. The relation
`Agrees T`: same clock, a cached reply is `respond T s k`, and a cached payload is the book's
payload for the clock's choice and messages, the clock being past the payload.

`book_local`: hence the book execution at a pointwise image `Wt T` of the table is table-local in
`T`, with budget the caller's evaluations plus `replyReads S + payloadReads S`.
-/
noncomputable section
namespace QromOT.BatchOT.Grouped.Lattice.Certified.Seeded.Lazy
open Cslib Cslib.Quantum Cslib.Crypto.Protocols.UC Cslib.Crypto.Protocols.UC.Quantum
open Cslib.Quantum.TableRegister Cslib.Crypto.Protocols.UC.Quantum.OracleHistory
open QromOT.BatchOT.Grouped.Shape QromOT.BatchOT.Grouped.Shape.Encoding
open QromOT.BatchOT.Grouped.Shape.Encoding.PublicRun
open QromOT.BatchOTq
open scoped Classical

variable {P : Params} {S : Shape P} [LocalCodec S.codec]
  (s : S.Sender) (k : S.First) (b : S.G → S.A) (v : P.OutSeed) (fake : Bool) (T : S.Table)

/-- The lazy machine agrees with the book at the table `T`. -/
def Agrees (x : Clock P) (z : Clock P × Cache S) : Prop :=
  z.1 = x ∧ (∀ r, z.2.1 = some r → r = respond T s k) ∧
    ∀ y, z.2.2 = some y → ∃ σ M, (x = .sent M σ ∨ x = .done M σ) ∧
      y = (mode fake (story T s k b v)).last σ M

theorem getReply_val {c : Option (S.Response × P.L)} (hc : ∀ r, c = some r → r = respond T s k) :
    val T (getReply s k c) = respond T s k := by
  cases c with
  | some r => exact hc r rfl
  | none => exact (reply_reads s k).val_eq (Reads.reply_returns T s k)

omit [LocalCodec S.codec] in
theorem payload_val (M : P.Pairs) (δ : P.L) (u : Correction P) :
    val T (Reads.payload s M δ u) = send T s M δ u :=
  (payload_reads s M δ u).val_eq (Reads.payload_returns T s M δ u)

omit [LocalCodec S.codec] in
theorem agrees_init (x : Clock P) : Agrees s k b v fake T x (x, none, none) :=
  ⟨rfl, by simp, by simp⟩

/-- One shown entry: the lazy answer is the book's, and the cache stays consistent. -/
theorem lazyAnswer_val (q : S.Schedule) (x : Clock P) (c : Option (S.Response × P.L))
    (p : Option (Payload P)) (hc : ∀ r, c = some r → r = respond T s k)
    (hp : ∀ y, p = some y → ∃ σ M, (x = .sent M σ ∨ x = .done M σ) ∧
      y = (mode fake (story T s k b v)).last σ M) :
    (val T (lazyAnswer s k b v fake (ask q x) (c, p))).1 =
        answer (mode fake (story T s k b v)) (ask q x) ∧
      (∀ r, (val T (lazyAnswer s k b v fake (ask q x) (c, p))).2.1 = some r →
        r = respond T s k) ∧
      ∀ y, (val T (lazyAnswer s k b v fake (ask q x) (c, p))).2.2 = some y →
        ∃ σ M, (tick q x = .sent M σ ∨ tick q x = .done M σ) ∧
          y = (mode fake (story T s k b v)).last σ M := by
  have keep : ∀ y, p = some y → ∃ σ M, (tick q x = .sent M σ ∨ tick q x = .done M σ) ∧
      y = (mode fake (story T s k b v)).last σ M := fun y hy => by
    obtain ⟨σ, M, hx, rfl⟩ := hp y hy
    exact ⟨σ, M, tick_keep hx, rfl⟩
  have hr := getReply_val s k T hc
  cases ha : ask q x with
  | none => exact ⟨rfl, hc, keep⟩
  | key => exact ⟨by cases fake <;> rfl, hc, keep⟩
  | response =>
    simp only [lazyAnswer, val_bind, hr]
    refine ⟨by cases fake <;> rfl, fun r h => (Option.some.inj h).symm, keep⟩
  | third σ =>
    simp only [lazyAnswer, val_bind, hr]
    refine ⟨by cases fake <;> rfl, fun r h => (Option.some.inj h).symm, keep⟩
  | last σ M =>
    cases p with
    | some y =>
      obtain ⟨σ', M', hx, rfl⟩ := hp y rfl
      obtain ⟨rfl, rfl⟩ := ask_sent hx ha
      exact ⟨rfl, hc, keep⟩
    | none =>
      simp only [lazyAnswer, val_bind, hr, payload_val]
      refine ⟨by cases fake <;> rfl, fun r h => (Option.some.inj h).symm, fun y h => ?_⟩
      cases h
      exact ⟨σ, M, (ask_last ha).2, by cases fake <;> rfl⟩

/-- **One activation**: the lazy machine simulates the book machine. -/
theorem lazyStep_val (i : _) (x : Clock P) (z : Clock P × Cache S)
    (hz : Agrees s k b v fake T x z) :
    (val T (lazyStep s k b v fake i z)).1 = (PublicRun.act (mode fake (story T s k b v)) i x).1 ∧
      Agrees s k b v fake T (PublicRun.act (mode fake (story T s k b v)) i x).2
        (val T (lazyStep s k b v fake i z)).2 := by
  rcases z with ⟨x', c, p⟩
  obtain ⟨rfl, hc, hp⟩ := hz
  rcases i with ⟨j, u⟩ | _ | q
  · refine ⟨rfl, rfl, hc, fun y hy => ?_⟩
    obtain ⟨σ, M, hx, rfl⟩ := hp y hy
    exact ⟨σ, M, accept_keep _ hx, rfl⟩
  · exact ⟨rfl, rfl, hc, hp⟩
  · rw [act_net]
    simp only [lazyStep, val_bind]
    obtain ⟨h1, h2, h3⟩ := lazyAnswer_val s k b v fake T q _ c p hc hp
    exact ⟨congrArg _ h1, rfl, h2, h3⟩

variable {Sid : Type} [DecidableEq Sid] (E : S.Encoding Sid) (sid : Sid)
  {W Ref α : Type} [Wires W] [Fintype Ref] [DecidableEq Ref]

omit [Wires W] in
/-- **The book machine is the lazy machine** at every table. -/
theorem book_lazy (Y : E.CallerProgram W α) (x : Clock P) (g : GlobalState S Sid) :
    E.compile sid (fun _ => T) (PublicRun.act (mode fake (story T s k b v))) Y x g =
      E.compile sid (fun _ => T) (fun i z => val T (lazyStep s k b v fake i z)) Y
        (x, none, none) g :=
  compile_congr E sid T (Agrees s k b v fake T)
    (fun i x z hz => lazyStep_val s k b v fake T i x z hz) Y x (x, none, none)
    (agrees_init s k b v fake T x) g

variable [∀ x, Nonempty (S.Value x)] {Wt : S.Table → S.Table}

/-- **The book execution is table-local**, with the reply and one payload as honest reads. -/
theorem book_local (hW : Pointwise Wt) (Y : E.CallerProgram W α) (x : Clock P)
    (g : GlobalState S Sid) {Q : ℕ} (hq : OracleComp.IsCostBounded (E.count W) Y Q) :
    TableLocal (Val := S.Value) Ref (Q + (replyReads S + payloadReads S)) (fun T =>
      E.compile sid (fun _ => Wt T) (PublicRun.act (mode fake (story (Wt T) s k b v))) Y x g) := by
  have h := compile_reads E sid (Ref := Ref) hW (lazyStep s k b v fake) (fun z => pot S z.2)
    (lazyStep_reads s k b v fake) Y (x, none, none) g hq
  simp only [pot, Option.isNone_none, ↓reduceIte] at h
  convert h using 2 with T
  exact book_lazy s k b v fake (Wt T) E sid Y x g

end QromOT.BatchOT.Grouped.Lattice.Certified.Seeded.Lazy
