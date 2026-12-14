import QromOT.Efficiency.Reduction.Codec.Draw
import QromOT.Security.Reduction.MLWE

namespace QromOT.BatchOT.Global.CertifiedFixedCodec
open Cslib Cslib.Probability Cslib.Crypto.Protocols.UC Cslib.Crypto.Protocols.UC.Quantum
open QromOT.BatchOTq CertifiedNetworkPorts CertifiedPartyUniform
open HonestQPTState (rows)
open Turing.MultiTapeTM
open Cslib.Probability.PMF (uniformOfFintype)
open scoped ENNReal

set_option backward.isDefEq.respectTransparency false

abbrev UniformSampler {A : ℕ → Type} [∀ k, Fintype (A k)] [∀ k, Nonempty (A k)]
    (a : ∀ k, BitCode (A k)) := EncodedSampler a (fun k => uniformOfFintype (A k))

namespace EncodedSampler

noncomputable def full {A : ℕ → Type} [∀ k, Fintype (A k)] [∀ k, Nonempty (A k)]
    {a : ∀ k, BitCode (A k)} (w : HasWidth a) (h : ∀ k, Function.Surjective (a k).enc) :
    UniformSampler a where
  draw k := sampleFull (a k) (h k)
  error := fun _ => 0
  close k := (eval_sampleFull (a k) (h k)).symm ▸ CloseTo.refl _
  ppt := sampleFull_ppt w h

noncomputable def uniformProd {A B : ℕ → Type}
    [∀ k, Fintype (A k)] [∀ k, Nonempty (A k)] [∀ k, Fintype (B k)] [∀ k, Nonempty (B k)]
    {a : ∀ k, BitCode (A k)} {b : ∀ k, BitCode (B k)}
    (ha : UniformSampler a) (hb : UniformSampler b) : UniformSampler (fun k => (a k).prod (b k)) :=
  (ha.prod hb).withLaw fun k => by
    rw [← Cslib.Probability.PMF.uniformOfFintype_prod]

noncomputable def uniformVector {A : ℕ → Type} [∀ k, Fintype (A k)] [∀ k, Nonempty (A k)]
    {a : ∀ k, BitCode (A k)} (s : UniformSampler a) {n : ℕ → ℕ}
    (hn : ComputableInPolyTime n encUnary encUnary) :
    UniformSampler (fun k => (a k).pi (n k)) :=
  (s.replicate hn).withLaw fun k => PMF.iid_uniformOfFintype (n k)

noncomputable def uniformTransfer {A B : ℕ → Type}
    [∀ k, Fintype (A k)] [∀ k, Nonempty (A k)] [∀ k, Fintype (B k)] [∀ k, Nonempty (B k)]
    {a : ∀ k, BitCode (A k)} (s : UniformSampler a) (e : ∀ k, B k ≃ A k) :
    UniformSampler (fun k => (a k).transfer (e k)) :=
  (s.transfer e).withLaw fun k => Cslib.Probability.PMF.uniformOfFintype_map_equiv (e k).symm

noncomputable def rowSample {F : ℕ → Params} {A : ℕ → Type} [∀ k, Finite (A k)]
    {a : ∀ k, BitCode (A k)} {source : ∀ k, ProbComp (A k)}
    (s : EncodedSampler a (fun k => (source k).eval))
    (n : ComputableInPolyTime (fun k => Fintype.card (F k).Row) encUnary encUnary) :
    EncodedSampler (fun k => rows (F k) (a k)) (fun k => (samplePi (ι := (F k).Row) (source k)).eval) :=
  ((s.replicate n).transfer (fun k => Equiv.arrowCongr (F k).rowEnum (Equiv.refl _))).withLaw fun k => by
    rw [PMF.iid_eq_pi, QromOT.BatchOTq.Final.samplePi_eval_pi]
    let e := Equiv.arrowCongr (F k).rowEnum (Equiv.refl (A k))
    change (PMF.pi (fun _ : Fin (Fintype.card (F k).Row) => (source k).eval)).map e.symm = _
    ext x
    rw [Cslib.Probability.PMF.map_equiv_apply, PMF.pi_apply, PMF.pi_apply]
    exact Fintype.prod_equiv (F k).rowEnum.symm _ _ (fun i => rfl)

/-- Canonical power-of-two residue words have no invalid encoding. -/
theorem surjective_zmod_pow (w : ℕ) :
    Function.Surjective (BitCode.zmod (2^w) w le_rfl).enc := by
  intro x
  change Fin w → Bool at x
  have hx := BitCode.bitsVal_lt x
  refine ⟨(BitCode.bitsVal x : ZMod (2^w)),?_⟩
  change BitCode.natBits w ((BitCode.bitsVal x : ZMod (2^w)).val) = x
  rw [ZMod.val_natCast, Nat.mod_eq_of_lt hx, BitCode.natBits_bitsVal]

noncomputable def bit : UniformSampler (fun _ => zmod2Code) :=
  full (ComputableInPolyTime.const 1) fun _ => surjective_zmod_pow 1

end EncodedSampler
end QromOT.BatchOT.Global.CertifiedFixedCodec
