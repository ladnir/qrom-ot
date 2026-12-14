import QromOT.Efficiency.Reduction.Codec.Honest
import QromOT.Efficiency.Reduction.Codec.Uniform

namespace QromOT.BatchOT.Global.CertifiedFixedCodec
open Cslib Cslib.Crypto.Protocols.UC Cslib.Crypto.Protocols.UC.Quantum
open QromOT.BatchOT QromOT.BatchOTq Receiver.Rows CertifiedNetworkCodecs
open HonestQPTState (TapeFields rows sendCoins)
open HonestQPTFrame Turing.MultiTapeTM

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 3000000

variable {F : ℕ → Params} {T : ∀ k, TapeFields (F k)} {D : ∀ k, Fields (F k)}
  {H : ∀ k, RowHiding (F k)} {tail : ∀ k, BitCode (H k).Tail}

private theorem uniform_nonce (w : FieldWidths F D T) (v : FieldValidity F D T) :
    UniformCode (fun k => SimQPT.nonce (F k)) :=
  let p := (UniformCode.mk w.pad v.pad).both
  ((UniformCode.mk w.key v.key).prod (p.prod p)).row w.rows

theorem uniform_honestCoins (w : FieldWidths F D T) (v : FieldValidity F D T)
    (ht : UniformCode tail) : UniformCode (fun k => honestCoins (F k) (T k) (D k) (tail k)) := by
  let b := UniformCode.ofConst zmod2Code
  let rb := b.row (F := F) w.rows
  let rk := (UniformCode.mk w.keygen v.keygen).row (F := F) w.rows
  let pk := (UniformCode.mk w.key v.key).both.row (F := F) w.rows
  let sd := UniformCode.mk w.seed v.seed
  let ab := UniformCode.mk w.outSeed v.outSeed
  let sc := UniformCode.mk (sendTape_width w) (valid_sendTape w v)
  let tails := ht.both.row (F := F) w.rows
  let c := b.pi w.n
  let W : UniformCode (fun k => SimQPT.checks (F k) (D k) (SimQPT.both zmod2Code)) :=
    (b.both.pi w.checks).transfer _
  let U := ((UniformCode.mk w.message v.message).pi (ComputableInPolyTime.const 2)).pi w.n
  let endFields := c.prod (W.prod U)
  let startFields := (uniform_nonce w v).prod (rb.prod (rk.prod (pk.prod
    (sd.prod (ab.prod (sc.prod (tails.prod endFields)))))))
  exact startFields.transfer _

theorem uniform_honestWrites (w : FieldWidths F D T) (v : FieldValidity F D T)
    {matrix : ∀ k, BitCode (F k).RowPub} (hm : UniformCode matrix) :
    UniformCode (fun k => honestWrites (F k) (matrix k)) := by
  let b := (UniformCode.ofConst zmod2Code).row (F := F) w.rows
  let key := UniformCode.mk w.key v.key
  let pk := key.both.row (F := F) w.rows
  let ch := (hm.prod key).row (F := F) w.rows
  exact ((uniform_nonce w v).prod (b.prod (pk.prod ch))).transfer _

private theorem uniform_rPhase (w : FieldWidths F D T) (v : FieldValidity F D T) :
    UniformCode (fun k => rPhase (F k) (D k)) := by
  apply UniformCode.transfer
  apply UniformCode.tagged
  intro i
  fin_cases i
  · exact UniformCode.ofConst BitCode.unit
  · exact UniformCode.ofConst BitCode.unit
  · exact UniformCode.ofConst BitCode.unit
  · exact UniformCode.ofConst BitCode.unit
  · exact (UniformCode.mk w.message v.message).pi w.n
  · exact UniformCode.ofConst BitCode.unit

private theorem uniform_view (w : FieldWidths F D T) (v : FieldValidity F D T) :
    UniformCode (fun k => SimQPT.view (F k) (D k)) := by
  let f1 := UniformCode.mk (flight1_width w) (valid_flight1 w v)
  let pkt := UniformCode.mk (packet_width w) (valid_packet w v)
  let dig : UniformCode (fun k => SimQPT.digestCode (F k)) :=
    ⟨w.digest,CertifiedPartyUniform.valid_transfer _ _ (SimQPT.valid_bits w.digest)⟩
  let W : UniformCode (fun k => SimQPT.checks (F k) (D k) (SimQPT.both zmod2Code)) :=
    ((UniformCode.ofConst zmod2Code).both.pi w.checks).transfer _
  exact (f1.prod (pkt.prod (dig.prod ((UniformCode.mk w.seed v.seed).prod
    (W.prod ((UniformCode.mk w.outSeed v.outSeed).prod (UniformCode.mk w.outSalt v.outSalt))))))).transfer _

private theorem uniform_flight (w : FieldWidths F D T) (v : FieldValidity F D T) :
    UniformCode (fun k => SimQPT.flight (F k) (D k)) := by
  apply UniformCode.transfer
  apply UniformCode.tagged
  intro i
  fin_cases i
  · exact ⟨flight1_width w,valid_flight1 w v⟩
  · exact ⟨w.digest,CertifiedPartyUniform.valid_transfer _ _ (SimQPT.valid_bits w.digest)⟩
  · exact ⟨w.seed,v.seed⟩
  · exact ⟨flight4_width w,valid_flight4 w v⟩
  · exact (UniformCode.mk w.outSeed v.outSeed).prod ((UniformCode.ofConst zmod2Code).pi w.n)
  · exact (UniformCode.mk w.outSalt v.outSalt).prod
      (((UniformCode.mk w.message v.message).pi (ComputableInPolyTime.const 2)).pi w.n)

theorem uniform_honestWarm (w : FieldWidths F D T) (v : FieldValidity F D T) :
    UniformCode (fun k => honestWarm (F k) (D k)) := by
  let c := ((UniformCode.ofConst zmod2Code).pi w.n).option
  let p := (((UniformCode.mk w.message v.message).pi (ComputableInPolyTime.const 2)).pi w.n).option
  let f := (uniform_flight w v).option
  let phase := (uniform_rPhase w v).prod ((UniformCode.ofConst sPhase).prod (f.prod f))
  exact ((uniform_view w v).prod (c.prod (p.prod (c.prod (p.prod phase))))).transfer _

private theorem uniform_sum {X Y : ℕ → Type} {a : ∀ k, BitCode (X k)} {b : ∀ k, BitCode (Y k)}
    (ha : UniformCode a) (hb : UniformCode b) :
    UniformCode (fun k => sumCode (a k) (b k)) := by
  apply UniformCode.transfer
  apply UniformCode.tagged
  intro i
  fin_cases i
  · exact ha
  · exact hb

theorem uniform_passiveFront (w : FieldWidths F D T) (v : FieldValidity F D T) :
    UniformCode (fun k => passiveFront (F k) (D k)) := by
  let d : UniformCode (fun k => SimQPT.digestCode (F k)) :=
    ⟨w.digest,CertifiedPartyUniform.valid_transfer _ _ (SimQPT.valid_bits w.digest)⟩
  let a := UniformCode.mk w.seed v.seed
  let m := (UniformCode.mk (message_width w) (valid_message w v)).option
  let patch := ((d.prod d).prod a).option
  let pr : UniformCode (fun k => prefixRecord (F k) (D k)) :=
    ((UniformCode.mk (flight1_width w) (valid_flight1 w v)).prod
      (d.prod (a.prod (UniformCode.mk (flight4_width w) (valid_flight4 w v))))).transfer _
  exact ((patch.prod (pr.option.prod ((UniformCode.ofConst prefixStage).prod (m.prod m)))).transfer _).option

theorem uniform_honestPrefix (w : FieldWidths F D T) (v : FieldValidity F D T)
    (ht : UniformCode tail) {matrix : ∀ k, BitCode (F k).RowPub} (hm : UniformCode matrix) :
    UniformCode (fun k => honestPrefix (F k) (T k) (D k) (tail k) (matrix k)) :=
  (uniform_sum (uniform_honestCoins w v ht) ((uniform_honestWrites w v hm).prod
    (uniform_honestWarm w v))).prod (uniform_passiveFront w v)

end QromOT.BatchOT.Global.CertifiedFixedCodec
