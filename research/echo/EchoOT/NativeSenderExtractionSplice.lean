module

public import EchoOT.NativeSenderReceiptStep
import all EchoOT.NativeSenderChoicePacked
import all EchoOT.NativeSenderChoiceFlight
import all EchoOT.NativeSenderReceiptNative
import all EchoOT.PackedInstance
import all EchoOT.SenderLWE
import all EchoOT.SenderSoundness
import all EchoOT.ProofInterface

/-!
# The LWE replay enters the native confirmation cut

The first-flight continuation can be evaluated by the stopped native
confirmation loop on the live table and residual. The receiver's retained
secret is supplied only when the stopped receiver command is routed.
-/

public section

namespace EchoOT.NativeSenderExtraction

open LocalUC NativeReplay NativeReplayActors NativeReplayScheduler NativeReplaySharedActivation
open NativeSenderChoicePacked NativeSenderChoiceReadout PackedInstance
open NativeSenderReceipt SenderProgramming

attribute [local instance] Parameters.prime

variable (p : Parameters) {Q V Proof PC SC Pad : ℕ → Type}
  [∀ i, Fintype (Q i)] [∀ i, DecidableEq (Q i)] [∀ i, Fintype (V i)] [∀ i, Nonempty (V i)]
variable (B : Backend p Q V Proof PC SC) (D : ProofDomains.Family p.Keys Q V Pad)
variable (ports : Ports p B D) (i : ℕ) (pub : p.Matrix i)
variable {W : ℕ} {R : Type} [Fintype R] (fits : D.oracle.addressWidth i + D.oracle.answerWidth i ≤ W)
variable (Z Adv : Controller D.oracle) (room : Room Z Adv i W) (cap : ℕ)
variable (physical : D.oracle.Address i) (logical : p.Keys i)

omit [∀ i, Fintype (Q i)] in
set_option backward.isDefEq.respectTransparency false in
/-- The labelled verifier submits the same statement to the proof scheme as
the native verifier on the rebound table. -/
theorem packed_verification (G : D.oracle.Table i)
    (ctx : SenderSoundness.Keys (primitives p B i pub) (D.tables i G).1)
    (c : Real.Branches (primitives p B i pub).ChallengeCipher) (π : Proof i) :
    let P : Real.Primitives (p.Keys i) := Bound p B D ports i pub G
    P.verify ctx.addresses (Real.keys P ctx.addresses) c π =
    SenderSoundness.verify (B.proofSystem i pub) (D.tables i G).2 ctx c π := by
  let P : Real.Primitives (p.Keys i) := Bound p B D ports i pub G
  change P.verify ctx.addresses (Real.keys P ctx.addresses) c π = _
  have mr : P.H = (D.tables i G).1 :=
    congrArg Real.Primitives.H (bound_primitives p B D ports i pub G)
  have key : Real.keys P ctx.addresses = ctx.key := by
    funext b
    unfold Real.keys SenderSoundness.Keys.key
    rw [mr]
  rw [key]
  change (D.readProgram i ((B.proofSystem i pub).verify (ctx.statement c) π)).run G =
    (((B.proofSystem i pub).verify (ctx.statement c) π).run (D.tables i G).2).1
  exact D.readProgram_run i G _

noncomputable def confirmationScore (G : D.oracle.Table i) (secret : Fin (p.dim i) → ZMod (p.q i))
    (b : Bool) (t : Real.Branches (p.Keys i))
    (s : Snapshot (NativeSenderChoice.Short D i (Instance p B D ports) pub))
    (v : World Z Adv (R := R) i) : ℝ :=
  let I := Instance p B D ports
  let r := firstSnapshot I i pub s t
  let ρ : Real.ReceiverTape (Bound p B D ports i pub G) :=
    ⟨secret, zeroError p B D ports i pub G, logical⟩
  let σ₀ := dummySender p B D ports i pub
  let σ : Real.SenderTape (Bound p B D ports i pub G) :=
    ⟨σ₀.challenge, σ₀.challengeCoins, σ₀.proofCoins, σ₀.messageCoins⟩
  (NativeReplay.run Z Adv (endpoint I i pub) (I.publicWord i {0} pub)
    (fun u req => stopped I i pub (Snapshot.capture u) req) (r.rank+1) (r.restore G)).score
      (fun leaf ψ => NativeReplay.native Z Adv (I.real i {0} pub G) (I.publicWord i {0} pub)
        (NativeCutMap.leafMap (native ρ σ b) leaf) ψ) v

set_option backward.isDefEq.respectTransparency false in
/-- A published flight continues from the same native snapshot. It keeps the table,
the joint state, the queued traffic, both clocks and the classical reply. -/
theorem continuation_at_receipt (G : D.oracle.Table i)
    (m : NativeHistory p B D ports i pub (W := W) Z Adv cap)
    (s : Snapshot (NativeSenderChoice.Short D i (Instance p B D ports) pub)) (q : Request)
    (issued : NativeSenderChoice.observe (R := R) D i (Instance p B D ports) pub fits Z Adv room cap m =
      some (.pending s q))
    (zCap : ∀ w, (CircuitPort.Description Z.circuit i (Z.read i w)).instructions.length ≤ cap)
    (aCap : ∀ w, (CircuitPort.Description Adv.circuit i (Adv.read i w)).instructions.length ≤ cap)
    (secret : Fin (p.dim i) → ZMod (p.q i)) (b : Bool) (t : Real.Branches (p.Keys i))
    (v : World Z Adv (R := R) i) :
    (tail (R := R) p B D ports i pub fits Z Adv room cap physical logical secret).accept
      (D.tables i G) m (.sent b t)
      (attach D i fits physical logical (environmentMemory fits Z Adv room.zMemory room.aMemory v)) =
      confirmationScore p B D ports i pub Z Adv logical G secret b t s v := by
  let I := Instance p B D ports
  let G₀ := referenceTable p B D i
  let ρ₀ : Real.ReceiverTape (Bound p B D ports i pub G₀) :=
    ⟨secret, zeroError p B D ports i pub G₀, logical⟩
  let σ₀ := dummySender p B D ports i pub
  let ρ : Real.ReceiverTape (Bound p B D ports i pub G) :=
    ⟨secret, zeroError p B D ports i pub G, logical⟩
  let σ : Real.SenderTape (Bound p B D ports i pub G) :=
    ⟨σ₀.challenge, σ₀.challengeCoins, σ₀.proofCoins, σ₀.messageCoins⟩
  let obs := NativeSenderChoice.observe (R := R) D i I pub fits Z Adv room cap
  have clocks (s' : Snapshot (NativeSenderChoice.Short D i I pub)) (q' : Request)
      (seen : obs m = some (.pending s' q')) :
      s'.envLeft ≤ Z.activations.eval i ∧ s'.sideLeft ≤ Adv.activations.eval i :=
    (NativeSenderChoice.observe_pending (R := R) D i I pub fits Z Adv room cap m s' q' seen).2
  have covers := suffix_within (R := R) D i fits I pub Z Adv room G₀ ρ₀ σ₀ G
    (obs m) (.sent b t) cap zCap aCap clocks
  calc
    _ = NativeSenderChoiceFlight.resumeScore D i I pub G₀ ρ₀ σ₀ Z Adv G s (.sent b t) v :=
      continuation_accept D i fits physical logical _ I pub Z Adv room G₀ ρ₀ σ₀ obs id G m
        (.sent b t) s q issued covers v
    _ = NativeSenderChoiceFlight.resumeScore D i I pub G ρ σ Z Adv G s (.sent b t) v := rfl
    _ = _ := (installed_receipt_eq D i I pub G ρ σ b Z Adv s t v).symm

set_option backward.isDefEq.respectTransparency false in
/-- On a noncolliding labelled branch the current table, initial snapshot and
joint amplitude are those of the original packed LWE replay. -/
theorem labelled_at_receipt (H : D.oracle.Table i)
    (v : World Z Adv (R := R) i) (unit : ‖v‖ = 1)
    (m : NativeHistory p B D ports i pub (W := W) Z Adv cap)
    (s : Snapshot (NativeSenderChoice.Short D i (Instance p B D ports) pub)) (q : Request)
    (issued : NativeSenderChoice.observe (R := R) D i (Instance p B D ports) pub fits Z Adv room cap m =
      some (.pending s q))
    (zCap : ∀ w, (CircuitPort.Description Z.circuit i (Z.read i w)).instructions.length ≤ cap)
    (aCap : ∀ w, (CircuitPort.Description Adv.circuit i (Adv.read i w)).instructions.length ≤ cap)
    (b : Bool) (choice : NativeSenderChoice.choice (R := R) D i (Instance p B D ports) pub fits Z Adv room cap m = some b)
    (seeds : Real.Branches (SenderLWE.Seed (p.q i) (p.rows i) (p.dim i)))
    (distinct : (seeds false).2 ≠ (seeds true).2) :
    let E := NativeSenderChoicePacked.replay p B D ports i fits Z Adv room cap physical logical v unit
    let G := (D.tables i).symm (SenderLWE.labelledUpdate pub (D.tables i H) seeds)
    let u := (E.pre pub).branch (D.tables i H) m
    E.labelledBranch pub (D.tables i H) m seeds =
      confirmationScore p B D ports i pub Z Adv logical G (seeds b).1.1 b
        (SenderLWE.labelledAddresses seeds) s
        (NativeSenderChoice.recover (R := R) D i fits Z Adv room physical logical u) := by
  let E := NativeSenderChoicePacked.replay p B D ports i fits Z Adv room cap physical logical v unit
  let G := (D.tables i).symm (SenderLWE.labelledUpdate pub (D.tables i H) seeds)
  let u := (E.pre pub).branch (D.tables i H) m
  let ψ := NativeSenderChoice.recover (R := R) D i fits Z Adv room physical logical u
  change E.labelledBranch pub (D.tables i H) m seeds =
    confirmationScore p B D ports i pub Z Adv logical G (seeds b).1.1 b
      (SenderLWE.labelledAddresses seeds) s ψ
  have flight := E.labelledBranch_issued pub (D.tables i H) m seeds (b := b) (by exact choice)
  rw [flight, ite_eq_right distinct]
  have table : D.tables i G = SenderLWE.labelledUpdate pub (D.tables i H) seeds :=
    (D.tables i).apply_symm_apply _
  have padded : u = attach D i fits physical logical
      (environmentMemory fits Z Adv room.zMemory room.aMemory ψ) := by
    exact NativeSenderChoice.branch_lifted D i (Instance p B D ports) pub fits Z Adv room cap
      physical logical H v zCap aCap unit m (.pending s q) issued
  change (tail (R := R) p B D ports i pub fits Z Adv room cap physical logical (seeds b).1.1).accept
    _ m (.sent b (SenderLWE.labelledAddresses seeds)) u = _
  rw [← table, padded]
  exact continuation_at_receipt p B D ports i pub fits Z Adv room cap physical logical G m s q issued
    zCap aCap (seeds b).1.1 b (SenderLWE.labelledAddresses seeds) ψ

end EchoOT.NativeSenderExtraction
