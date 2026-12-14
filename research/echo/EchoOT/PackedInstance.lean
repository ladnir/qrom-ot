module

public import EchoOT.PackedSender
public import EchoOT.ProofDomains
public import CslibFrontier.Probability.Product
import all EchoOT.LocalUC

/-!
# A native instance for the single packed OT

The public setup contains the sampled scalar matrix. The honest tapes sample a uniform
secret, independent bounded errors, a uniform opposite address, independent encryption
coins, and the prover's tape. A proof provider supplies its read-only prover and verifier,
and its private sampler. Only the ideal simulator can write the local oracle.
-/
public section
namespace EchoOT.PackedInstance

open Cslib Cslib.Probability
open ReceiverPrefix (Setup Key)
open PackedReceiverMachine (Scheme)
open LocalUC (Instance Codec Word)

def independently {α : Type} (draw : ProbComp α) : (k : ℕ) → ProbComp (Fin k → α)
  | 0 => pure Fin.elim0
  | k+1 => do
    let x ← draw
    Fin.cons x <$> independently draw k

theorem independently_law {α : Type} [Finite α] (draw : ProbComp α) (k : ℕ) :
    (independently draw k).eval = PMF.pi (fun _ => draw.eval) := by
  induction k with
  | zero =>
    simp only [independently, ProbComp.eval_pure]
    ext x
    have eq : x = Fin.elim0 := Subsingleton.elim _ _
    simp [eq, PMF.pi_apply]
  | succ k ih => rw [independently, ProbComp.eval_bind, PMF.pi_fin_succ]; simp_rw [ProbComp.eval_map, ih]

structure Parameters where
  q : ℕ → ℕ
  prime : ∀ i, Fact (q i).Prime
  rows : ℕ → ℕ
  dim : ℕ → ℕ
  challenge : ℕ → ℕ
  message : ℕ → ℕ
  packing : ℕ → ℕ
  packing_pos : ∀ i, 0 < packing i
  bound : ℕ → ℕ

namespace Parameters
variable (p : Parameters)
abbrev Matrix (i : ℕ) := Setup (p.q i) (p.rows i) (p.dim i)
abbrev Keys (i : ℕ) := Key (p.q i) (p.rows i)
abbrev Error (i : ℕ) := {e : ℤ // |e| ≤ (p.bound i : ℤ)}
end Parameters

variable (p : Parameters) {Q V Proof PC SC Pad : ℕ → Type}
  [∀ i, Fintype (V i)] [∀ i, Nonempty (V i)] [∀ i, DecidableEq (Q i)]
attribute [local instance] Parameters.prime

structure Backend (p : Parameters) (Q V Proof PC SC : ℕ → Type) where
  proofSystem : ∀ i, p.Matrix i →
    Scheme (Q i) (V i) (Proof i) (PC i) (SC i) (p.q i) (p.rows i) (p.dim i) (p.challenge i) (p.packing i)
  noise : ∀ i, ProbComp (p.Error i)
  proverDraw : ∀ i, p.Matrix i → ProbComp (PC i)
  prover_law : ∀ i A, (proverDraw i A).eval = (proofSystem i A).proverTape
  defaultValue : ∀ i, V i

variable (B : Backend p Q V Proof PC SC)
abbrev primitives (i : ℕ) (A : p.Matrix i) :=
  PackedSender.primitives (ℓ := p.message i) A (p.packing i) (p.packing_pos i) (p.bound i)
    (B.proofSystem i A) (fun _ => 0, fun _ => B.defaultValue i)

noncomputable def receiverTape (i : ℕ) (A : p.Matrix i) : ProbComp (Real.ReceiverTape (primitives p B i A)) := do
  let secret ← ProbComp.uniform (SenderLWE.Secret (p.q i) (p.dim i))
  let errors ← independently (B.noise i) (p.rows i)
  let opposite ← ProbComp.uniform (p.Keys i)
  return ⟨secret, errors, opposite⟩

noncomputable def senderTape (i : ℕ) (A : p.Matrix i) : ProbComp (Real.SenderTape (primitives p B i A)) := do
  let challenge ← ProbComp.uniform (PackedRegev.Bits (p.challenge i))
  let encryption ← ProbComp.uniform (Real.Branches ((primitives p B i A).ChallengeCoins))
  let prover ← B.proverDraw i A
  let payload ← ProbComp.uniform (Real.Branches ((primitives p B i A).MessageCoins))
  return ⟨challenge, encryption, prover, payload⟩

variable (D : ProofDomains.Family p.Keys Q V Pad)

structure Ports (p : Parameters) {Q V Proof PC SC Pad : ℕ → Type}
    [∀ i, Fintype (V i)] [∀ i, Nonempty (V i)] [∀ i, DecidableEq (Q i)]
    (B : Backend p Q V Proof PC SC) (D : ProofDomains.Family p.Keys Q V Pad) where
  setup : ∀ i, p.Matrix i ↪ Word
  input : ∀ i, Codec (Ideal.Input (PackedRegev.Bits (p.message i)))
  output : ∀ i, Codec (Ideal.Output (PackedRegev.Bits (p.message i)))
  query : ∀ i A, Codec (Network.Query (primitives p B i A))
  reply : ∀ i A, Codec (Network.Reply (primitives p B i A))
  schedule : Codec Ideal.Schedule
  readiness : Codec Ideal.Readiness
  program : ∀ i, Codec (D.oracle.Entry i)

variable (ports : Ports p B D)

/-- The actual native endpoints both use this setup, packet format and proof instance. -/
@[expose] noncomputable def instanceAt : LocalUC.Instance D.oracle where
  Public := p.Matrix
  K := p.Keys
  group := fun _ => inferInstance
  eqKey := fun _ => inferInstance
  setup := fun i => ProbComp.uniform (p.Matrix i)
  encodeSetup := ports.setup
  primitives := primitives p B
  eqChallenge := fun _ _ => inferInstance
  routines := fun i A => D.routines i (primitives p B i A) (B.proofSystem i A)
  tapes := fun i A => do
    let receiver ← receiverTape p B i A
    Prod.mk receiver <$> senderTape p B i A
  partyInput := fun i _ => ports.input i
  partyOutput := fun i _ => ports.output i
  realQuery := ports.query
  realReply := ports.reply
  idealQuery := ports.schedule
  idealReply := ports.readiness
  program := ports.program

theorem setup_law (i : ℕ) :
    ((instanceAt p B D ports).setup i).eval = PMF.uniformOfFintype (p.Matrix i) := ProbComp.eval_uniform (p.Matrix i)

theorem bound_primitives (i : ℕ) (A : p.Matrix i) (H : D.oracle.Table i) :
    ((instanceAt p B D ports).routines i A).bind H =
      ProofInterface.withTables (primitives p B i A) (B.proofSystem i A) (D.tables i H) :=
  D.routines_bind i _ _ H


instance Parameters.finiteError (p : Parameters) (i : ℕ) : Finite (p.Error i) := by
  let code (x : p.Error i) : Fin (2 * p.bound i + 1) :=
    ⟨(x.val + (p.bound i : ℤ)).toNat, by
      have h := (abs_le.mp x.property).2
      omega⟩
  apply Finite.of_injective code
  intro x y h
  have h' := congrArg Fin.val h
  change (x.val + (p.bound i : ℤ)).toNat = (y.val + (p.bound i : ℤ)).toNat at h'
  have xl := (abs_le.mp x.property).1
  have yl := (abs_le.mp y.property).1
  apply Subtype.ext
  omega

noncomputable def fieldNoise (i : ℕ) : PMF (ZMod (p.q i)) :=
  (B.noise i).eval.map (fun x => (x.val : ZMod (p.q i)))

omit [∀ i, Fintype (V i)] [∀ i, Nonempty (V i)] [∀ i, DecidableEq (Q i)] in
theorem errorVector_law (i : ℕ) :
    ((independently (B.noise i) (p.rows i)).eval.map
      (fun x j => ((x j).val : ZMod (p.q i)))) =
        PMF.pi (fun _ => fieldNoise p B i) := by
  rw [independently_law]
  exact (PMF.pi_map (ι := Fin (p.rows i)) (α := fun _ => p.Error i) (β := fun _ => ZMod (p.q i)) (fun _ => (B.noise i).eval) (fun _ x => (x.val : ZMod (p.q i)))).symm

def receiverSeed (i : ℕ) (A : p.Matrix i) (t : Real.ReceiverTape (primitives p B i A)) :
    SenderLWE.Seed (p.q i) (p.rows i) (p.dim i) :=
  ((t.secret, fun j => ((t.error j).val : ZMod (p.q i))), t.opposite)

omit [∀ i, Fintype (V i)] [∀ i, Nonempty (V i)] in
/-- The simulator reduction sees exactly the independent LWE secret, field errors
and opposite address sampled by the native honest receiver. -/
theorem receiverSeed_law (i : ℕ) (A : p.Matrix i) :
    (receiverTape p B i A).eval.map (receiverSeed p B i A) =
      SenderLWE.seedLaw (fieldNoise p B i) := by
  unfold receiverTape SenderLWE.seedLaw SenderLWE.tapeLaw
  simp only [ProbComp.eval_bind, ProbComp.eval_pure, ProbComp.eval_uniform, PMF.map_bind,
    PMF.pure_map, PMF.bind_bind, PMF.bind_map]
  simp_rw [← errorVector_law p B i, PMF.bind_map]
  rfl


omit [∀ i, Fintype (V i)] [∀ i, Nonempty (V i)] [∀ i, DecidableEq (Q i)] in
theorem fieldNoise_supported (i : ℕ) (x : ZMod (p.q i))
    (h : x ∈ (fieldNoise p B i).support) :
    ∃ z : ℤ, (z : ZMod (p.q i)) = x ∧ |z| ≤ (p.bound i : ℤ) := by
  rw [fieldNoise, _root_.PMF.mem_support_map_iff] at h
  obtain ⟨e, _, he⟩ := h
  exact ⟨e.val, he, e.property⟩

omit [∀ i, Fintype (V i)] [∀ i, Nonempty (V i)] in
/-- The challenge, both branch coins, the prover's declared tape and both payload
coins are independent conditional on the actual public setup. -/
theorem senderTape_law (i : ℕ) (A : p.Matrix i) :
    (senderTape p B i A).eval =
      (PMF.uniformOfFintype (PackedRegev.Bits (p.challenge i))).bind (fun r =>
      (PMF.uniformOfFintype (Real.Branches ((primitives p B i A).ChallengeCoins))).bind (fun c =>
      ((B.proofSystem i A).proverTape).bind (fun π =>
      (PMF.uniformOfFintype (Real.Branches ((primitives p B i A).MessageCoins))).map (fun w =>
        (⟨r, c, π, w⟩ : Real.SenderTape (primitives p B i A)))))) := by
  simp only [senderTape, ProbComp.eval_bind, ProbComp.eval_pure, ProbComp.eval_uniform,
    B.prover_law, PMF.map, Function.comp_def]

theorem realTapes_law (i : ℕ) (A : p.Matrix i) (H : D.oracle.Table i) :
    ((instanceAt p B D ports).realTapes i A H).eval =
      (receiverTape p B i A).eval.bind (fun t => (senderTape p B i A).eval.map (fun u =>
        (((instanceAt p B D ports).routines i A).receiverTape H t,
          ((instanceAt p B D ports).routines i A).senderTape H u))) := by
  simp only [LocalUC.Instance.realTapes, instanceAt, ProbComp.eval_map, ProbComp.eval_bind,
    PMF.map_bind, PMF.map_comp, Function.comp_def]

end EchoOT.PackedInstance
