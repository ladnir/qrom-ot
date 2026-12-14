import EchoOT.BatchOT.Global.M6FixedCodecSender
import EchoOT.BatchOT.Global.M6HonestQPTNormalize
import EchoOT.BatchOT.Global.M6SimQPTValidity

/-! # Uniform widths and validation for fixed private states -/

namespace EchoOT.BatchOT.Global.M6FixedCodec
open Cslib Cslib.Crypto.Protocols.UC Cslib.Crypto.Protocols.UC.Quantum
open EchoOT.BatchOT EchoOT.BatchOTq M6NetworkCodecs M6PartyUniform
open M6HonestQPTState (TapeFields rows recvCoins receiverPhase)
open Turing.MultiTapeTM

set_option backward.isDefEq.respectTransparency false

/-- A width computation and its image validator are used together whenever a
state slot is padded or concatenated. -/
structure UniformCode {X : ℕ → Type} (c : ∀ k, BitCode (X k)) : Prop where
  width : HasWidth c
  valid : HasValidation c

namespace UniformCode

theorem ofConst {X : Type} (c : BitCode X) : UniformCode (fun _ => c) :=
  ⟨ComputableInPolyTime.const _,valid_const c⟩

theorem prod {X Y : ℕ → Type} {a : ∀ k, BitCode (X k)} {b : ∀ k, BitCode (Y k)}
    (ha : UniformCode a) (hb : UniformCode b) : UniformCode (fun k => (a k).prod (b k)) :=
  ⟨width_prod ha.width hb.width,valid_prod ha.valid hb.valid ha.width⟩

theorem transfer {X Y : ℕ → Type} {a : ∀ k, BitCode (X k)} (h : UniformCode a)
    (e : ∀ k, Y k ≃ X k) : UniformCode (fun k => (a k).transfer (e k)) :=
  ⟨h.width,valid_transfer _ _ h.valid⟩

theorem option {X : ℕ → Type} {a : ∀ k, BitCode (X k)} (h : UniformCode a) :
    UniformCode (fun k => option (a k)) :=
  ⟨width_option h.width,valid_option h.valid h.width⟩

theorem pi {X : ℕ → Type} {a : ∀ k, BitCode (X k)} {n : ℕ → ℕ}
    (h : UniformCode a) (hn : ComputableInPolyTime n encUnary encUnary) :
    UniformCode (fun k => (a k).pi (n k)) :=
  ⟨width_pi h.width hn,valid_pi h.valid h.width hn⟩

theorem row {F : ℕ → Params} {X : ℕ → Type} {a : ∀ k, BitCode (X k)}
    (h : UniformCode a) (n : ComputableInPolyTime (fun k => Fintype.card (F k).Row) encUnary encUnary) :
    UniformCode (fun k => rows (F k) (a k)) :=
  (h.pi n).transfer _

theorem both {X : ℕ → Type} {a : ∀ k, BitCode (X k)} (h : UniformCode a) :
    UniformCode (fun k => M6SimQPT.both (a k)) :=
  (h.pi (ComputableInPolyTime.const 2)).transfer _

theorem tagged {n : ℕ} {X : ℕ → Fin n → Type} {a : ∀ k i, BitCode (X k i)}
    (h : ∀ i, UniformCode (fun k => a k i)) :
    UniformCode (fun k => BitCode.tagged (a k)) :=
  ⟨width_tagged (fun i => (h i).width),valid_tagged (fun i => (h i).valid) (fun i => (h i).width)⟩

end UniformCode

variable {F : ℕ → Params} {T : ∀ k, TapeFields (F k)} {D : ∀ k, Fields (F k)}

theorem uniform_senderCoins (w : M6HonestQPTFrame.FieldWidths F D T)
    (v : M6HonestQPTFrame.FieldValidity F D T) :
    UniformCode (fun k => senderCoins (F k) (T k) (D k)) := by
  let b := (UniformCode.ofConst zmod2Code).row (F := F) w.rows
  let k : UniformCode (fun k => rows (F k) (T k).keygen) :=
    (UniformCode.mk w.keygen v.keygen).row w.rows
  let p := (UniformCode.mk w.pad v.pad).both
  let n : UniformCode (fun k => M6SimQPT.nonce (F k)) :=
    ((UniformCode.mk w.key v.key).prod (p.prod p)).row w.rows
  exact (b.prod (k.prod (n.prod ((UniformCode.mk w.seed v.seed).prod
    (UniformCode.mk w.outSeed v.outSeed))))).transfer _

theorem uniform_senderMemory (w : M6HonestQPTFrame.FieldWidths F D T)
    (v : M6HonestQPTFrame.FieldValidity F D T) :
    UniformCode (fun k => senderMemory (F k) (T k) (D k)) := by
  open M6HonestQPTFrame in
  let co := UniformCode.mk (recvTape_width w) (valid_recvTape w v)
  let k := UniformCode.mk (flight1_width w) (valid_flight1 w v)
  let c : UniformCode (fun k => choice (F k)) :=
    (UniformCode.ofConst zmod2Code).pi w.n
  let m := (UniformCode.mk (message_width w) (valid_message w v)).option
  let ph := UniformCode.mk (phase_width w) (valid_phase w v)
  exact (co.prod (k.prod (c.option.prod (ph.prod (m.prod m))))).transfer _

theorem uniform_senderPrefix (w : M6HonestQPTFrame.FieldWidths F D T)
    (v : M6HonestQPTFrame.FieldValidity F D T) :
    UniformCode (fun k => senderPrefix (F k) (T k) (D k)) :=
  (uniform_senderCoins w v).prod (uniform_senderMemory w v)

end EchoOT.BatchOT.Global.M6FixedCodec
