import QromOT.Efficiency.Reduction.Codec.Draw
import QromOT.Grouped.Certified.Codes.WireFields
import QromOT.Security.Receiver.Rows.Hiding

/-! # X2a: exact encoded samplers from the security parameter

`Exact c draw` says that one fair-coin machine, clocked polynomially in the unary security
parameter `k`, outputs exactly the word `word (c k) x` with `x ← draw k`: the output law is
the pushforward of `(draw k).eval` under the code, with no statistical error.

Building blocks (all exact):

* `exact_uniform`, `exact_of_law`: a uniform draw (or any draw with the uniform law) over a type
  with a full code of polynomial-time unary width (one fair coin per bit, `sampleFull_ppt`);
* `exact_samplePi`: independent draws `samplePi` of a uniform draw (product law);
* `Exact.prod`: two independent fields, coded side by side (`BitCode.prod`);
* `Exact.map_word`, `Exact.transfer`: change the type along a map that preserves the word;
* `Exact.congr`: change the draw without changing its law.

Consumers: `Exact.preprocess` (any input with a unary-computable parameter) and `Exact.param`
(the `encPPTParam n` input of `DepQPTCertificate.init`).
-/

noncomputable section
set_option backward.isDefEq.respectTransparency false
namespace QromOT.BatchOT.Grouped.Lattice.FourWay.Sample

open Cslib Cslib.Probability Cslib.Crypto.Protocols.UC Cslib.Crypto.Protocols.UC.Quantum
open Turing.MultiTapeTM
open QromOT.BatchOT.Global
open CertifiedNetworkPorts (word)
open CertifiedPartyUniform (HasWidth)
open Wire (Full)
open QromOT.BatchOTq (samplePi)
open Cslib.Probability.PMF (uniformOfFintype pi_uniformOfFintype)

variable {X Y : ℕ → Type}

/-- **Exact encoded sampler**: the word of a draw is uniform strict PPT in the unary security
parameter, with the exact law of the draw. -/
def Exact (c : ∀ k, BitCode (X k)) (draw : ∀ k, ProbComp (X k)) : Prop :=
  IsPPTOn encUnary encBits (fun k => word (c k) <$> draw k)

namespace Exact

variable {c : ∀ k, BitCode (X k)} {d d' : ∀ k, ProbComp (X k)}

/-- Only the law of the draw matters. -/
theorem congr (h : Exact c d) (he : ∀ k, (d k).eval = (d' k).eval) : Exact c d' :=
  IsPPTOn.congr h fun k => by rw [ProbComp.eval_map, ProbComp.eval_map, he k]

/-- Any input with a polynomial-time unary parameter. -/
theorem preprocess (h : Exact c d) {α : Type} {input : α ↪ List Bool} {κ : α → ℕ}
    (hκ : ComputableInPolyTime κ input encUnary) :
    IsPPTOn input encBits (fun a => word (c (κ a)) <$> d (κ a)) :=
  IsPPTOn.preprocess (program := fun k => word (c k) <$> d k) h hκ

/-- The parameter input of `DepQPTCertificate.init`. -/
theorem param (h : Exact c d) (n : ℕ) :
    IsPPTOn (encPPTParam n) encBits (fun p => word (c p.secParam) <$> d p.secParam) :=
  h.preprocess (by fun_prop)

/-- Change the type along a map preserving the word. -/
theorem map_word (h : Exact c d) {c' : ∀ k, BitCode (Y k)} (f : ∀ k, X k → Y k)
    (hf : ∀ k x, word (c' k) (f k x) = word (c k) x) :
    Exact c' (fun k => f k <$> d k) :=
  IsPPTOn.congr h fun k => by
    rw [Functor.map_map]
    exact congrArg (fun g => ProbComp.eval (g <$> d k)) (funext fun x => (hf k x).symm)

/-- Transfer the code along an equivalence. -/
theorem transfer (h : Exact c d) (e : ∀ k, Y k ≃ X k) :
    Exact (fun k => (c k).transfer (e k)) (fun k => (e k).symm <$> d k) :=
  h.map_word (fun k => (e k).symm) fun k x => by
    change List.ofFn (((c k).transfer (e k)).enc ((e k).symm x)) = List.ofFn ((c k).enc x)
    rw [BitCode.transfer_enc, Equiv.apply_symm_apply]

/-- Two independent fields, coded side by side. -/
theorem prod {a : ∀ k, BitCode (X k)} {b : ∀ k, BitCode (Y k)} {da : ∀ k, ProbComp (X k)}
    {db : ∀ k, ProbComp (Y k)} (ha : Exact a da) (hb : Exact b db) :
    Exact (fun k => (a k).prod (b k)) (fun k => do
      let x ← da k
      let y ← db k
      pure (x, y)) :=
  (SimQPT.appendDraw_ppt ha hb).congr fun k => by
    simp only [SimQPT.appendDraw, ProbComp.eval_bind, ProbComp.eval_map, ProbComp.eval_pure,
      PMF.bind_map, PMF.map_bind, PMF.pure_map, Function.comp_def, CertifiedFixedCodec.word_prod]

end Exact

/-- A uniform draw over a type with a full code of polynomial-time width. -/
theorem exact_uniform [∀ k, Fintype (X k)] [∀ k, Nonempty (X k)] {c : ∀ k, BitCode (X k)}
    (w : HasWidth c) (f : ∀ k, Full (c k)) : Exact c (fun k => ProbComp.uniform (X k)) :=
  (CertifiedFixedCodec.sampleFull_ppt w f).congr fun k => by
    rw [ProbComp.eval_map, ProbComp.eval_map, CertifiedFixedCodec.eval_sampleFull,
      ProbComp.eval_uniform]

/-- Any draw with the uniform law over a type with a full code of polynomial-time width. -/
theorem exact_of_law [∀ k, Fintype (X k)] [∀ k, Nonempty (X k)] {c : ∀ k, BitCode (X k)}
    (w : HasWidth c) (f : ∀ k, Full (c k)) {d : ∀ k, ProbComp (X k)}
    (h : ∀ k, (d k).eval = uniformOfFintype (X k)) : Exact c d :=
  (exact_uniform w f).congr fun k => by rw [ProbComp.eval_uniform, h k]

/-- Independent draws of a uniform draw are uniform on the function type. -/
theorem samplePi_uniform {ι α : Type} [Fintype ι] [DecidableEq ι] [Fintype α] [Nonempty α]
    {S : ProbComp α} (hS : S.eval = uniformOfFintype α) :
    (samplePi (ι := ι) S).eval = uniformOfFintype (ι → α) := by
  have h : (samplePi (ι := ι) S).eval = Cslib.Probability.PMF.pi fun _ => S.eval := by
    ext x
    rw [QromOT.BatchOTq.Receiver.Rows.samplePi_eval, Cslib.Probability.PMF.pi_apply]
  rw [h, hS, pi_uniformOfFintype]

/-- Independent uniform draws, coded by a full code of polynomial-time width. -/
theorem exact_samplePi {ι α : ℕ → Type} [∀ k, Fintype (ι k)] [∀ k, DecidableEq (ι k)]
    [∀ k, Fintype (α k)] [∀ k, Nonempty (α k)] {c : ∀ k, BitCode (ι k → α k)}
    (w : HasWidth c) (f : ∀ k, Full (c k)) {S : ∀ k, ProbComp (α k)}
    (hS : ∀ k, (S k).eval = uniformOfFintype (α k)) :
    Exact c (fun k => samplePi (ι := ι k) (S k)) :=
  exact_of_law w f fun k => samplePi_uniform (hS k)

end QromOT.BatchOT.Grouped.Lattice.FourWay.Sample
