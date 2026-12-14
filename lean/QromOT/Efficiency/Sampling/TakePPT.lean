import QromOT.Efficiency.Sampling.TakeWrites

/-! # Projecting the two private updates from the sampled passive state -/

noncomputable section
namespace QromOT.BatchOT.Global.CertifiedFixedCodec
open Cslib Cslib.Crypto.Protocols.UC Cslib.Crypto.Protocols.UC.Quantum
open QromOT.BatchOTq Compact.PassiveReduction Receiver.Rows CertifiedNetworkCodecs CertifiedNetworkPorts
open HonestQPTState (TapeFields rows)
open SimQPT (nonce both)
open CertifiedPartyUniform Turing.MultiTapeTM ComputableInPolyTime

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1700000
variable {P : Params} {H : RowHiding P}

open HonestQPTFrame (FieldWidths FieldValidity)
open CertifiedRows (nonceWidth projectLeft projectRight)
variable {X : Type} {enc : X ↪ List Bool} {k : X → ℕ}
  {F : ℕ → Params} {T : ∀ j, TapeFields (F j)} {D : ∀ j, Fields (F j)}
  {hide : ∀ j, RowHiding (F j)} {tail : ∀ j, BitCode (hide j).Tail}
  {matrix : ∀ j, BitCode (F j).RowPub}

theorem takeWrites_ppt (w : FieldWidths F D T) (v : FieldValidity F D T)
    (hm : UniformCode matrix)
    (hk : ComputableInPolyTime k enc encUnary)
    (t : ∀ x, (F (k x)).Table) (b : ∀ x, (F (k x)).BindTable)
    (ch : ∀ x, CorruptSender.Lattice.Challenge (F (k x)))
    (st : ∀ x, State (hide (k x)))
    (hch : ComputableInPolyTime (fun x => word (challenge (F (k x)) (matrix (k x))) (ch x))
      enc encBits)
    (hs : ComputableInPolyTime (fun x =>
      word (honestInner (F (k x)) (T (k x)) (D (k x)) (tail (k x)) (matrix (k x))) (st x))
      enc encBits) :
    ComputableInPolyTime (fun x => word (honestWrites (F (k x)) (matrix (k x)))
      (readyValue (hide (k x)) (t x) (b x) (ch x) (st x)).1) enc encBits := by
  have hb : HasWidth (fun j => rows (F j) zmod2Code) := width_pi (const _) w.rows
  have pr := (unary_add' (nonceWidth w) hb).comp hk
  have hc : HasWidth (fun j => rows (F j) (T j).keygen) := width_pi w.keygen w.rows
  have ha : HasWidth (fun j => both (F j).keyCode) := width_pi w.key (const 2)
  have keys : HasWidth (fun j => rows (F j) (both (F j).keyCode)) := width_pi ha w.rows
  have hn := (uniform_honestWrites w v hm).width.comp hk
  have data := bitsDropWithInput hs (const 1)
  have flag := ComputableInPolyTime.decide_eq' (encB := encBits)
    (bitsTakeWithInput hs (const 1)) (const [true])
  have cold := bitsAppend (bitsAppend (bitsTakeWithInput data pr)
    (bitsTakeWithInput (bitsDropWithInput (bitsDropWithInput data pr) (hc.comp hk))
      (keys.comp hk))) hch
  refine (flag.ite (bitsTakeWithInput data hn) cold).of_enc_eq ?_
  intro x
  rw [← takeWrites_eq (T (k x)) (D (k x)) (tail (k x))]
  simp only [takeWrites,decide_eq_true_eq,Function.comp_apply]

theorem hashPrefix_eq (d : Fields P) (s : FS.PassiveReads.Small P) :
    ((word (passiveFront P d) (some s)).drop 1).take (prefixPatch P).width =
    word (prefixPatch P) s.hashes := by
  simp only [passiveFront,senderOptionSome,List.drop_succ_cons,List.drop_zero,
    word_transfer,Equiv.coe_fn_mk,CertifiedFixedCodec.word_prod]
  rw [← length_word (prefixPatch P) s.hashes,List.take_left]

theorem hashPrefix_ppt (w : FieldWidths F D T)
    (hk : ComputableInPolyTime k enc encUnary)
    (s : ∀ x, FS.PassiveReads.Small (F (k x)))
    (hs : ComputableInPolyTime (fun x =>
      word (passiveFront (F (k x)) (D (k x))) (some (s x))) enc encBits) :
    ComputableInPolyTime (fun x =>
      word (prefixPatch (F (k x))) (s x).hashes) enc encBits := by
  have hd : HasWidth (fun j => SimQPT.digestCode (F j)) := w.digest
  have hw : HasWidth (fun j => prefixPatch (F j)) :=
    width_option (width_prod (width_prod hd hd) w.seed)
  exact (bitsTakeWithInput (bitsDropWithInput hs (const 1)) (hw.comp hk)).of_enc_eq
    fun x => congrArg encBits (hashPrefix_eq (D (k x)) (s x)).symm

end QromOT.BatchOT.Global.CertifiedFixedCodec
