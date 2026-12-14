import QromOT.Efficiency.Realization.DefaultReal

/-! Canonical fallback states for normalization in all corruption branches. -/

noncomputable section
set_option backward.isDefEq.respectTransparency false
namespace QromOT.BatchOT.Global.CertifiedStrictDefault

open Cslib Cslib.Probability Cslib.Crypto Cslib.Crypto.Protocols.UC Cslib.Crypto.Protocols.UC.Quantum
open QromOT.BatchOT QromOT.BatchOTq Compact Receiver.Rows CertifiedNetworkCodecs CertifiedNetworkPorts
open HonestQPTState (TapeFields rows)
open CertifiedFixedCodec CertifiedProfile PassiveQPTInit SimQPT CertifiedPartyUniform
open CertifiedSender (KeyReplyPort)
open Turing.MultiTapeTM ComputableInPolyTime

variable {Sid : Type} [Session Sid] [DecidableEq Sid] {F : ℕ → Params}
  [∀ k, Nonempty (F k).Table] [∀ k, Nonempty (F k).Seed] [∀ k, Nonempty (F k).OutSeed]
  [∀ k, Nonempty {Δ : (F k).L // (F k).π Δ = 1}] [∀ k, Nonempty (F k).Salt]
  [∀ k, Nonempty (F k).Offset] [∀ k, Nonempty (F k).OutSalt]
  [∀ k, Nonempty (F k).Row] [∀ k, Nonempty (F k).RowPub]
  (I : Instances F) (D : ∀ k, Fields (F k)) (sid : Sid)
  {s : ℕ} {sidCode : Sid ↪ BitString s} {coords : ∀ k, QromOT.BatchOT.CertifiedHash.Codecs (F k)}
  {port : KeyReplyPort F} (r : ReductionFields I D sid port sidCode coords)
  (d : ScalarDefaults I D sid r)

abbrev widths := CertifiedStrictInitFamily.simWidths r.sizes r.tailCode.width

def nonceDefault : DefaultWord (fun k => nonce (F k)) :=
  (r.key.prod (r.pad.both.prod r.pad.both)).row (F := F) r.sizes.rows

def keyTapeDefault : DefaultWord (fun k => keyTape (F k) (r.tapes k)) :=
  (r.keygen.both.row (F := F) r.sizes.rows).transfer _

def senderFallback : DefaultWord (fun k => SimQPT.senderMemory (F k) (r.tapes k) (D k)) where
  val k := senderInitial ((nonceDefault I D sid r).val k) ((keyTapeDefault I D sid r).val k)
  ppt := (bitsAppend (nonceDefault I D sid r).ppt
    (bitsAppend (keyTapeDefault I D sid r).ppt (senderBlank_ppt (widths I D sid r)))).of_enc_eq
      (fun k => congrArg encBits (by rw [word_senderInitial,List.append_assoc]))

def passiveFallback : DefaultWord (fun k => honestMemory (F k) (r.tapes k) (D k) (r.tail k)) := by
  let n := nonceDefault I D sid r
  let sc := sendDefault I D sid r d
  let tl := d.tail.both.row (F := F) r.sizes.rows
  let W := ((DefaultWord.ofConst zmod2Code 0).both.vector r.sizes.checks).transfer
    (fun k => Equiv.arrowCongr (D k).checks (Equiv.refl _))
  let fr : DefaultWord (fun k => fresh (F k) (r.tapes k) (D k) (r.tail k)) :=
    (n.prod (r.seed.prod (r.outSeed.prod (sc.prod (tl.prod W))))).transfer _
  refine ⟨fun k => .fresh (fr.val k), ?_⟩
  exact (bitsAppend (bitsAppend (const (tagWord (0 : Fin 2))) fr.ppt)
    (passivePadding_ppt (widths I D sid r))).of_enc_eq
      (fun k => congrArg encBits (word_passiveFresh (r.tapes k) (D k) (r.tail k) (fr.val k)))

def digestDefault : DefaultWord (fun k => digestCode (F k)) where
  val k := (bitVecEquiv (F k).wb).symm (fun _ => false)
  ppt := ((bitsReplicate false).comp r.sizes.digest).of_enc_eq fun k => by
    change encBits (List.ofFn (bitVecEquiv (F k).wb ((bitVecEquiv (F k).wb).symm _))) =
      encBits (List.replicate (F k).wb false)
    rw [Equiv.apply_symm_apply,List.ofFn_const]

def receiverFallback : DefaultWord (fun k => SimQPT.receiverMemory (F k) (r.tapes k) (D k)) := by
  let l := d.label.row (F := F) r.sizes.rows
  let e := d.encryption.row (F := F) r.sizes.rows
  let h := digestDefault I D sid r
  let o := d.message.vector r.sizes.n
  refine ⟨fun k => receiverInitial (l.val k) (d.salt.val k) (d.offset.val k) (d.offset.val k)
    (e.val k) (h.val k) (o.val k) (d.outSalt.val k), ?_⟩
  let front := bitsAppend l.ppt (bitsAppend d.salt.ppt (bitsAppend d.offset.ppt (bitsAppend d.offset.ppt e.ppt)))
  let back := bitsAppend d.outSalt.ppt (bitsAppend h.ppt
    (bitsAppend o.ppt (receiverBlank_ppt (widths I D sid r))))
  refine (bitsAppend front back).of_enc_eq ?_
  intro k
  apply congrArg encBits
  rw [word_receiverInitial]
  simp only [List.append_assoc]

def mailFallback : DefaultWord (fun k => mail (F k) (D k)) :=
  ⟨fun _ => (none,none), mailBlank_ppt (widths I D sid r)⟩

def stateAtDefault (C : Finset (Fin 2)) :
    DefaultWord (fun k => codeAt (F k) (r.tapes k) (D k) (r.tail k) C) := by
  by_cases hn : C = ∅
  · simpa only [codeAt,dite_eq_left hn] using (passiveFallback I D sid r d).transfer
      (fun k => Equiv.cast (show StateAt (F k) (I.hide k) C = PassiveRuntime.Memory (I.hide k) by simp [StateAt,hn]))
  by_cases hs : C = {0}
  · simpa only [codeAt,dite_eq_right hn,dite_eq_left hs] using (senderFallback I D sid r).transfer
      (fun k => Equiv.cast (show StateAt (F k) (I.hide k) C = SenderRuntime.Memory (F k) by simp [StateAt,hs]))
  by_cases hr : C = {1}
  · simpa only [codeAt,dite_eq_right hn,dite_eq_right hs,dite_eq_left hr] using (receiverFallback I D sid r d).transfer
      (fun k => Equiv.cast (show StateAt (F k) (I.hide k) C = ReceiverRuntime.Memory (F k) by simp [StateAt,hr]))
  · simpa only [codeAt,dite_eq_right hn,dite_eq_right hs,dite_eq_right hr] using (mailFallback I D sid r).transfer
      (fun k => Equiv.cast (show StateAt (F k) (I.hide k) C = (Option (FS.Message (F k)) × Option (FS.Message (F k))) by
        simp [StateAt,hn,hs,hr]))

def fallbackWord (C : Finset (Fin 2)) :
    DefaultWord (fun k => stateCode I D sid r.tapes r.tail k C) :=
  (stateAtDefault I D sid r d C).transfer (fun k => Equiv.cast
    (state_eq (F k) sid (I.enc k) (I.key k) (I.cfg k) (I.hide k) k C))

abbrev fallback (k : ℕ) (C : Finset (Fin 2)) : NativeState I sid k C :=
  (fallbackWord I D sid r d C).val k

end QromOT.BatchOT.Global.CertifiedStrictDefault
