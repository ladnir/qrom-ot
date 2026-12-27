module

public import CslibFrontier.Crypto.Protocols.UC.Quantum.Extraction.HiddenReply
public import CslibFrontier.Crypto.Protocols.UC.Quantum.MapReply
public import QromOT.Security.Sender.Bridge.PacketBook
import QromOT.Security.Sender.Bridge.Projection

/-!
# The sender's packet oracle with the first hit returned to its simulator

The packet adapter selects the route that excludes no addresses. The first request
returns the outcome of the upstream recording step, even when that outcome is `none`.
All subsequent requests return `none` without touching the device or bookkeeping.

The two projection laws below concern callers that see only `Unit` on extraction.
The simulator that sees the address needs the separate erasure argument in `Bridge.Erase`.
-/

@[expose] public section

namespace QromOT.BatchOTq.Sender.Bridge

open Cslib Cslib.Quantum Cslib.Crypto.Protocols.UC Cslib.Crypto.Protocols.UC.Quantum
  Cslib.Crypto.Protocols.UC.Quantum.Extraction

variable {X : Type} {a n : ℕ}

/-- The address is visible only on the simulator side of the adapter. -/
abbrev AddressReply : HiddenPort X n → Type
  | .ro p => RoutedOracle.Port.Reply (fun _ => Fin n → Bool) p
  | .extract _ => Option X

/-- Routed calls keep their replies. An extraction returns only the unit value. -/
def hideAddress : (q : HiddenPort X n) → AddressReply q → HiddenPort.Reply q
  | .ro _, v => v
  | .extract _, _ => ()

/-- Hide the address while retaining the complete packet bookkeeping. -/
abbrev forget {O : Type} (M : QMachine O (fun _ : Empty => Empty) OracleSpec.empty
    (HiddenPort.Lend (X := X) a n) AddressReply) :
    QMachine O (fun _ : Empty => Empty) OracleSpec.empty
      (HiddenPort.Lend (X := X) a n) HiddenPort.Reply :=
  M.mapReply hideAddress

/-- The state carried by the upstream oracle after dropping the read log. -/
def Book.project (b : Book X n) : ExtractState X n := ⟨b.cut, b.bad⟩

variable [Fintype X]

/-- The table keeps the sender's log but never produces an extracted address. -/
noncomputable abbrev TableOracle [DecidableEq X] (n : ℕ) (addr : (Fin a → Bool) → Option X) :
    QMachine Empty (fun _ : Empty => Empty) OracleSpec.empty
      (HiddenPort.Lend (X := X) a n) AddressReply where
  State := TableRegister.Table (fun _ : X => Fin n → Bool) × Book X n
  init := (fun T => (T, Book.init)) <$> ProbComp.uniform _
  handle
    | .ro (.query S) => fun s =>
        (fun _ => ((), s)) <$> ((tableHiddenRO (n := n) addr).handle (.ro (.query S))).run s.1
    | .ro (.read x) => fun s => pure (s.1 x, (s.1, s.2.read x (s.1 x)))
    | .extract t => fun s => pure (none, (s.1, s.2.extract t none))

variable [LinearOrder X]

/-- Read a packet using the same compressed-oracle step as the upstream machine. -/
noncomputable def readAct (x : X) (b : Book X n) :
    ProbOracleComp (ClosedPorts (ExtractWires X n ⊕ Empty)) ((Fin n → Bool) × Book X n) :=
  RoutedOracle.readStep (fun _ => Function.Embedding.refl _)
    ((extractLayout X n).map Function.Embedding.inl) x fun v => pure (v, b.read x v)

/-- The sender receives the very same value that is written to the cut. -/
noncomputable def extractAct (t : Fin n → Bool) (b : Book X n) :
    ProbOracleComp (ClosedPorts (ExtractWires X n ⊕ Empty)) (Option X × Book X n) :=
  recordFirstHitStep ((extractLayout X n).map Function.Embedding.inl)
    ((extractRec X n).trans Function.Embedding.inl)
    (fun i q h => extractRec_missesDB X n i q (Sum.inl.inj h)) (extractRecEnc X) t
    fun ξ => pure (ξ, b.extract t ξ)

/-- The full oracle keeps the log and replies with the recorded first hit once. -/
noncomputable abbrev ExtractableOracle (n : ℕ) (addr : (Fin a → Bool) → Option X) :
    QMachine (ExtractWires X n) (fun _ : Empty => Empty) OracleSpec.empty
      (HiddenPort.Lend (X := X) a n) AddressReply where
  State := Book X n
  init := pure Book.init
  handle
    | .ro (.query S) => fun b =>
        (fun _ => ((), b)) <$> ((extractRO addr).handle (.ro (.query S))).run b.project
    | .ro (.read x) => fun b => readAct x b
    | .extract t => fun b =>
        match b.cut with
        | none => extractAct t b
        | some _ => pure (none, b)

variable (addr : (Fin a → Bool) → Option X)

/-- The read log can be discarded after projecting every handler, including repeated requests. -/
theorem handle_project (q : HiddenPort X n) (b : Book X n) :
    Prod.map id Book.project <$> ((forget (ExtractableOracle n addr)).handle q).run b =
      ((extractRO addr).handle q).run b.project := by
  rcases q with (S | x) | t
  · rfl
  · rfl
  · rcases b with ⟨_ | c, l, bad⟩ <;> rfl

variable {WZ β Ref : Type} [Wires WZ] [Fintype Ref] [DecidableEq Ref]
  (Z : ProbOracleComp (QPorts WZ (HiddenPort.Lend (X := X) a n) HiddenPort.Reply) β)
  (ρ : DeviceState (Wires.card WZ) Ref Unit)

omit [LinearOrder X] in
/-- The table projection preserves the blind caller's output, including invalid addresses. -/
theorem run_forget_table [DecidableEq X] :
    (forget (TableOracle n addr)).run Z ρ = (tableHiddenRO addr).run Z ρ := by
  refine QMachine.run_eq_of_map _ _ Prod.fst ?_ ?_ Z ρ
  · change (ProbComp.uniform _).eval =
      (((fun T => (T, Book.init)) <$> ProbComp.uniform _).eval.map Prod.fst)
    rw [ProbComp.eval_map, PMF.map_comp]
    exact (PMF.map_id _).symm
  · rintro ((S | x) | t) s <;> rfl

/-- Joint law of caller output, recorded cut and late-disagreement flag. -/
theorem runState_forget_extractable :
    ((forget (ExtractableOracle n addr)).runState Z ρ).map (Prod.map id Book.project) =
      runExtractRO addr Z ρ := by
  refine (runState_project (forget (ExtractableOracle n addr)) (extractRO addr) Book.project ?_ (handle_project addr) Z ρ).trans ?_
  · change (pure (Book.project (Book.init : Book X n)) : ProbComp _).eval =
      (pure (Book.init : Book X n) : ProbComp _).eval.map Book.project
    rw [ProbComp.eval_pure, ProbComp.eval_pure, PMF.pure_map]
  · rw [QMachine.runState, ProbOracleComp.runWith_sample_bind]
    change PMF.map _ ((pure (Book.project (Book.init : Book X n)) : ProbComp _).eval.bind _) = _
    rw [ProbComp.eval_pure, PMF.pure_bind]
    rfl

/-- Output law for the blind extractable oracle. -/
theorem run_forget_extractable :
    (forget (ExtractableOracle n addr)).run Z ρ = (extractRO addr).run Z ρ := by
  refine QMachine.run_eq_of_map _ _ Book.project ?_ (handle_project addr) Z ρ
  change (pure (Book.project (Book.init : Book X n)) : ProbComp _).eval =
    (pure (Book.init : Book X n) : ProbComp _).eval.map Book.project
  rw [ProbComp.eval_pure, ProbComp.eval_pure, PMF.pure_map]

/-- The probability measured in the sender hybrid is exactly the upstream late-disagreement law. -/
theorem bad_eq_lateDisagree :
    ((forget (ExtractableOracle n addr)).runState Z ρ).map (fun p => p.2.bad) =
      (runExtractRO addr Z ρ).map (fun p => p.2.lateDisagree) := by
  rw [← runState_forget_extractable, PMF.map_comp]
  rfl

end QromOT.BatchOTq.Sender.Bridge
