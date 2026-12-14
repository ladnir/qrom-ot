import QromOT.Efficiency.Reduction.Codec.UniformDraw
import QromOT.Efficiency.Reduction.Codec.InitHonest

/-! # Construct reduction samplers from scalar and cryptographic coin laws -/

namespace QromOT.BatchOT.Global.CertifiedFixedCodec
open Cslib Cslib.Probability Cslib.Crypto.Protocols.UC Cslib.Crypto.Protocols.UC.Quantum
open QromOT.BatchOT QromOT.BatchOTq Compact Receiver.Rows CertifiedNetworkCodecs
open HonestQPTState (TapeFields rows sendCoins)
open Cslib.Probability.PMF (uniformOfFintype)
open Turing.MultiTapeTM

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 9000000

variable {F : ℕ → Params} {T : ∀ k, TapeFields (F k)} {D : ∀ k, Fields (F k)}
  {H : ∀ k, RowHiding (F k)} {tail : ∀ k, BitCode (H k).Tail}
  [∀ k, Nonempty (F k).Seed] [∀ k, Nonempty (F k).OutSeed]

/-- Key generation is sampled from its supplied law, unlike the independent
uniform first nonce and binary branch selections. -/
structure SenderFields (keyS : ∀ k, ProbComp (F k).KeyCoins) where
  key : UniformSampler (fun k => (F k).keyCode)
  pad : UniformSampler (fun k => (F k).padCode)
  seed : UniformSampler (fun k => (F k).seedCode)
  outSeed : UniformSampler (fun k => (D k).outSeed)
  keygen : EncodedSampler (fun k => (T k).keygen) (fun k => (keyS k).eval)

namespace EncodedSampler
noncomputable def uniformRows {A : ℕ → Type} [∀ k, Fintype (A k)] [∀ k, Nonempty (A k)]
    {a : ∀ k, BitCode (A k)} (s : UniformSampler a)
    (n : ComputableInPolyTime (fun k => Fintype.card (F k).Row) encUnary encUnary) :
    UniformSampler (fun k => rows (F k) (a k)) :=
  (s.uniformVector n).uniformTransfer (fun k => Equiv.arrowCongr (F k).rowEnum (Equiv.refl _))

noncomputable def uniformBoth {A : ℕ → Type} [∀ k, Fintype (A k)] [∀ k, Nonempty (A k)]
    {a : ∀ k, BitCode (A k)} (s : UniformSampler a) :
    UniformSampler (fun k => SimQPT.both (a k)) :=
  by
  unfold SimQPT.both
  exact uniformTransfer (B := fun k => ZMod 2 → A k)
    (s.uniformVector (n := fun _ => 2) (ComputableInPolyTime.const 2))
    (fun k => Equiv.arrowCongr (ZMod.finEquiv 2).symm (Equiv.refl (A k)))

noncomputable def uniformChecks {A : ℕ → Type} [∀ k, Fintype (A k)] [∀ k, Nonempty (A k)]
    {a : ∀ k, BitCode (A k)} (s : UniformSampler a)
    (n : ComputableInPolyTime (fun k => Fintype.card (F k).Check) encUnary encUnary) :
    UniformSampler (fun k => SimQPT.checks (F k) (D k) (a k)) :=
  (s.uniformVector n).uniformTransfer (fun k => Equiv.arrowCongr (D k).checks (Equiv.refl _))
end EncodedSampler

variable {keyS : ∀ k, ProbComp (F k).KeyCoins}

noncomputable def nonceSampler (w : HonestQPTFrame.FieldWidths F D T)
    (sc : SenderFields (T := T) (D := D) keyS) :
    UniformSampler (fun k => SimQPT.nonce (F k)) :=
  (sc.key.uniformProd (sc.pad.uniformBoth.uniformProd sc.pad.uniformBoth)).uniformRows w.rows

noncomputable def senderCoinsDraw (w : HonestQPTFrame.FieldWidths F D T)
    (sc : SenderFields (T := T) (D := D) keyS) :
    EncodedSampler (fun k => senderCoins (F k) (T k) (D k))
      (fun k => (FS.KeyMemory.Coins.sample (keyS k)).eval) := by
  let s := (EncodedSampler.bit.uniformRows (F := F) w.rows).prod
    ((sc.keygen.rowSample (F := F) w.rows).prod
      ((nonceSampler w sc).prod (sc.seed.prod sc.outSeed)))
  refine (s.transfer _).withLaw fun k => ?_
  simp [FS.KeyMemory.Coins.sample, ProbComp.eval_uniform, ProbComp.eval_bind, PMF.map_bind, PMF.map_comp, Function.comp_def]

variable [∀ k, Nonempty {Δ : (F k).L // (F k).π Δ = 1}]
  [∀ k, Nonempty (F k).Salt] [∀ k, Nonempty (F k).Offset] [∀ k, Nonempty (F k).OutSalt]

structure HonestFields (encS : ∀ k, ProbComp (F k).EncCoins)
    (keyS : ∀ k, ProbComp (F k).KeyCoins) extends SenderFields (T := T) (D := D) keyS where
  label : UniformSampler (fun k => (F k).labCode)
  odd : UniformSampler (fun k => (T k).odd)
  salt : UniformSampler (fun k => (F k).saltCode)
  offset : UniformSampler (fun k => (F k).offsetCode)
  outSalt : UniformSampler (fun k => (F k).outSaltCode)
  enc : EncodedSampler (fun k => (T k).encryption) (fun k => (encS k).eval)
  message : UniformSampler (fun k => (D k).message)
  tailDraw : UniformSampler tail

variable {encS : ∀ k, ProbComp (F k).EncCoins}

noncomputable def sendCoinsDraw (w : HonestQPTFrame.FieldWidths F D T)
    (sc : HonestFields (T := T) (D := D) (tail := tail) encS keyS) :
    EncodedSampler (fun k => sendCoins (F k) (T k)) (fun k => (sendCoinsS (F k) (encS k)).eval) := by
  let s := (sc.label.uniformRows (F := F) w.rows).prod (sc.odd.prod (sc.salt.prod
    (sc.offset.prod (sc.offset.prod ((sc.enc.rowSample (F := F) w.rows).prod sc.outSalt)))))
  refine (s.transfer _).withLaw fun k => ?_
  simp [sendCoinsS, ProbComp.eval_uniform, ProbComp.eval_bind, PMF.map_bind, PMF.map_comp, Function.comp_def]

noncomputable def honestCoinsDraw (w : HonestQPTFrame.FieldWidths F D T)
    (sc : HonestFields (T := T) (D := D) (tail := tail) encS keyS) :
    EncodedSampler (fun k => honestCoins (F k) (T k) (D k) (tail k))
      (fun k => (Compact.PassiveReduction.coins (encS k) (keyS k) (H k)).eval) := by
  let b := EncodedSampler.bit
  let k := sc.keygen.rowSample (F := F) w.rows
  let pk := sc.key.uniformBoth.uniformRows (F := F) w.rows
  let tl := sc.tailDraw.uniformBoth.uniformRows (F := F) w.rows
  let c := b.uniformVector w.n
  let W := b.uniformBoth.uniformChecks (F := F) (D := D) w.checks
  let U := (sc.message.uniformVector (ComputableInPolyTime.const 2)).uniformVector w.n
  let tailFields := (sendCoinsDraw w sc).prod (tl.prod (c.prod (W.prod U)))
  let s := (nonceSampler w sc.toSenderFields).prod ((b.uniformRows (F := F) w.rows).prod
    (k.prod (pk.prod (sc.seed.prod (sc.outSeed.prod tailFields)))))
  refine (s.transfer _).withLaw fun k => ?_
  simp [Compact.PassiveReduction.coins, ProbComp.eval_uniform, ProbComp.eval_bind, PMF.map_bind, PMF.map_comp, Function.comp_def]
  rfl

end QromOT.BatchOT.Global.CertifiedFixedCodec
