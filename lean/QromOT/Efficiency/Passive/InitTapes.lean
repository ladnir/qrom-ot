import QromOT.Efficiency.Passive.InitBlank

/-! Derive simulator tape samplers from the shared field samplers. -/

noncomputable section
set_option backward.isDefEq.respectTransparency false
namespace QromOT.BatchOT.Global.PassiveQPTInit

open Cslib Cslib.Probability Cslib.Crypto.Protocols.UC.Quantum
open QromOT.BatchOT QromOT.BatchOTq Compact Receiver.Rows CertifiedNetworkCodecs CertifiedNetworkPorts
open SimQPT
open HonestQPTFrame (FieldWidths)
open HonestQPTState (TapeFields rows sendCoins)
open CertifiedFixedCodec
open Turing.MultiTapeTM ComputableInPolyTime
open CertifiedPartyUniform
open scoped ENNReal

variable {F : ℕ → Params} {D : ∀ k, Fields (F k)} {T : ∀ k, TapeFields (F k)}
  {H : ∀ k, RowHiding (F k)} {tail : ∀ k, BitCode (H k).Tail}

def sampleBoth {A : ℕ → Type} [∀ k, Finite (A k)] {a : ∀ k, BitCode (A k)}
    {source : ∀ k, ProbComp (A k)} (s : EncodedSampler a (fun k => (source k).eval)) :
    EncodedSampler (fun k => both (a k)) (fun k => (samplePi (ι := ZMod 2) (source k)).eval) :=
  ((s.replicate (n := fun _ => 2) (ComputableInPolyTime.const 2)).transfer (Y := fun k => ZMod 2 → A k)
    (fun k => Equiv.arrowCongr (ZMod.finEquiv 2).symm.toEquiv (Equiv.refl (A k)))).withLaw fun k => by
      rw [PMF.iid_eq_pi,Final.samplePi_eval_pi]
      let e := Equiv.arrowCongr (ZMod.finEquiv 2).symm.toEquiv (Equiv.refl (A k))
      change (PMF.pi (fun _ : Fin 2 => (source k).eval)).map e.symm = _
      ext x
      rw [PMF.map_equiv_apply,PMF.pi_apply,PMF.pi_apply]
      exact Fintype.prod_equiv (ZMod.finEquiv 2).symm.toEquiv _ _ (fun _ => rfl)

def senderKeyTape (w : FieldWidths F D T) {keyS : ∀ k, ProbComp (F k).KeyCoins}
    (h : EncodedSampler (fun k => (T k).keygen) (fun k => (keyS k).eval)) :
    EncodedSampler (fun k => keyTape (F k) (T k))
      (fun k => (samplePi (ι := (F k).Row × ZMod 2) (keyS k)).eval) :=
  (((sampleBoth h).rowSample (F := F) w.rows).transfer (fun k => Equiv.curry (F k).Row (ZMod 2) (F k).KeyCoins)).withLaw
    (fun k => by
      rw [Final.samplePi_eval_pi,Final.samplePi_eval_pi]
      simp only [Final.samplePi_eval_pi]
      ext x
      rw [PMF.map_equiv_apply,PMF.pi_apply,PMF.pi_apply,Fintype.prod_prod_type]
      simp only [PMF.pi_apply]
      rfl)

def digestSampler (w : FieldWidths F D T) :
    UniformSampler (fun k => digestCode (F k)) :=
  EncodedSampler.full w.digest (fun k x => ⟨(bitVecEquiv (F k).wb).symm x,by
    change bitVecEquiv (F k).wb ((bitVecEquiv (F k).wb).symm x) = x
    exact Equiv.apply_symm_apply _ _⟩)

variable [∀ k, Nonempty (F k).Seed] [∀ k, Nonempty (F k).OutSeed]
  [∀ k, Nonempty {Δ : (F k).L // (F k).π Δ = 1}] [∀ k, Nonempty (F k).Salt]
  [∀ k, Nonempty (F k).Offset] [∀ k, Nonempty (F k).OutSalt]
  {encS : ∀ k, ProbComp (F k).EncCoins} {keyS : ∀ k, ProbComp (F k).KeyCoins}

variable (w : FieldWidths F D T) (sc : HonestFields (T := T) (D := D) (tail := tail) encS keyS)

abbrev passiveNonce := nonceSampler w sc.toSenderFields
abbrev sendTape := sendCoinsDraw w sc
abbrev tailTape := sc.tailDraw.uniformBoth.uniformRows (F := F) w.rows
abbrev checkTape := EncodedSampler.bit.uniformBoth.uniformChecks (F := F) (D := D) w.checks
abbrev labelTape := sc.label.uniformRows (F := F) w.rows
abbrev encTape := sc.enc.rowSample (F := F) w.rows
abbrev outputTape := sc.message.uniformVector w.n

def passiveTape (k : ℕ) : ProbComp (PassiveCoins (H k)) :=
  passiveDraw ((passiveNonce w sc).draw k) (sc.seed.draw k) (sc.outSeed.draw k) ((sendTape w sc).draw k)
    ((tailTape w sc).draw k) ((checkTape (D := D) w).draw k)

def senderTape (k : ℕ) : ProbComp (SenderRuntime.Memory (F k)) :=
  senderDraw ((passiveNonce w sc).draw k) ((senderKeyTape w sc.keygen).draw k)

def receiverTape (k : ℕ) : ProbComp (ReceiverRuntime.Memory (F k)) :=
  receiverDrawPacked ((labelTape w sc).draw k) (sc.salt.draw k) (sc.offset.draw k)
    ((encTape w sc).draw k) ((digestSampler w).draw k) ((outputTape w sc).draw k) (sc.outSalt.draw k)

def primitiveError (k : ℕ) : ℝ≥0∞ :=
  (passiveNonce w sc).error k + sc.seed.error k + sc.outSeed.error k + (sendTape w sc).error k +
    (tailTape w sc).error k + (checkTape (D := D) w).error k + (senderKeyTape w sc.keygen).error k +
    (labelTape w sc).error k + sc.salt.error k + sc.offset.error k + sc.offset.error k + (encTape w sc).error k +
    (digestSampler w).error k + (outputTape w sc).error k + sc.outSalt.error k

end QromOT.BatchOT.Global.PassiveQPTInit
