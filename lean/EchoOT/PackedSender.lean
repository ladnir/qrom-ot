module

public import EchoOT.PackedDecryption
public import EchoOT.PackedReceiverMachine
public import EchoOT.SenderSoundness

/-!
# Bounded errors for the packed sender theorem

The same packed primitives serve both the receiver and sender comparisons.
An honest receiver error is a vector of bounded signed lifts. Every seed
in the support of the LWE experiment has such a representative.
-/

public section

namespace EchoOT.PackedSender

open ReceiverPrefix (Setup Key)
open PackedReceiverMachine (ReceiverAlgorithms Scheme)
open Cslib Cslib.Probability

variable {q N n m ℓ : ℕ} [Fact q.Prime]
variable {Q V Proof PC SC : Type} [DecidableEq Q]

abbrev Error (N B : ℕ) := Fin N → {e : ℤ // |e| ≤ (B : ℤ)}

abbrev algorithms (A : Setup q N n) (g : ℕ) (hg : 0 < g) (B : ℕ) :
    ReceiverAlgorithms q N n m ℓ g where
  Secret := SenderLWE.Secret q n
  Error := Error N B
  normalKey := fun s e => SenderLWE.normalKey A (s, fun i => ((e i).1 : ZMod q))
  decryptChallenge := PackedRegev.decrypt g hg
  decryptMessage := PackedRegev.decrypt g hg

/-- Instantiate the existing packed protocol with honest bounded-error keys and total decoding. -/
abbrev primitives (A : Setup q N n) (g : ℕ) (hg : 0 < g) (B : ℕ)
    (S : Scheme Q V Proof PC SC q N n m g) (H : ProofInterface.Tables (Key q N) Q V) :
    Real.Primitives (Key q N) :=
  PackedReceiverMachine.primitives A (PackedRegev.scale q g) (algorithms (ℓ := ℓ) A g hg B) S H

/-- Every challenge encrypted to a normal key decodes, including with adversarial coins. -/
theorem challenge_correct (A : Setup q N n) (g : ℕ) (hg : 0 < g) (B : ℕ)
    (S : Scheme Q V Proof PC SC q N n m g) (H : ProofInterface.Tables (Key q N) Q V)
    (spacing : 2 * N * B < q / 2 ^ g) :
    SenderSoundness.ChallengeCorrect (primitives (ℓ := ℓ) A g hg B S H) := by
  intro secret error r Y
  exact PackedRegev.decrypt_encrypt A
    (secret, fun i => ((error i).1 : ZMod q)) g B hg r Y
    (fun i => (error i).1) (fun _ => rfl) (fun i => (error i).2) spacing

omit [DecidableEq Q] in
theorem seed_tape_support (noise : PMF (ZMod q)) (seed : SenderLWE.Seed q N n)
    (sampled : seed ∈ (SenderLWE.seedLaw noise).support) :
    seed.1 ∈ (SenderLWE.tapeLaw noise).support := by
  rw [SenderLWE.seedLaw, PMF.mem_support_bind_iff] at sampled
  obtain ⟨tape, tapeSupport, addressSupport⟩ := sampled
  rw [PMF.mem_support_map_iff] at addressSupport
  obtain ⟨a, _, same⟩ := addressSupport
  exact congrArg Prod.fst same ▸ tapeSupport

/-- The LWE key associated with any sampled tape and address is normal for these
primitives, with the seed's retained secret. -/
theorem normal_key_on_seed_support (A : Setup q N n) (g : ℕ) (hg : 0 < g) (B : ℕ)
    (S : Scheme Q V Proof PC SC q N n m g) (H : ProofInterface.Tables (Key q N) Q V)
    (noise : PMF (ZMod q))
    (supported : ∀ x ∈ noise.support, ∃ z : ℤ, (z : ZMod q) = x ∧ |z| ≤ (B : ℤ))
    (seed : SenderLWE.Seed q N n) (sampled : seed ∈ (SenderLWE.seedLaw noise).support) :
    ∃ e : (primitives (ℓ := ℓ) A g hg B S H).Error,
      (primitives (ℓ := ℓ) A g hg B S H).normalKey seed.1.1 e = SenderLWE.normalKey A seed.1 := by
  have sampledTape := seed_tape_support noise seed sampled
  choose lift liftCast liftBound using
    fun i => supported (seed.1.2 i) (PackedRegev.tapeError_mem_support noise seed.1 sampledTape i)
  let error : Error N B := fun i => ⟨lift i, liftBound i⟩
  refine ⟨error, ?_⟩
  change SenderLWE.normalKey A (seed.1.1, fun i => ((error i).1 : ZMod q)) = _
  have tapeEq : (seed.1.1, fun i => ((error i).1 : ZMod q)) = seed.1 :=
    Prod.ext rfl (funext liftCast)
  rw [tapeEq]

theorem example_spacing_iff (B : ℕ) : 2 * 4485 * B < 469762049 / 2 ^ 7 ↔ B ≤ 409 := by
  change 8970 * B < 3670016 ↔ B ≤ 409
  omega

theorem example_spacing : 2 * 4485 * 255 < 469762049 / 2 ^ 7 :=
  (example_spacing_iff 255).2 (by decide)

end EchoOT.PackedSender
