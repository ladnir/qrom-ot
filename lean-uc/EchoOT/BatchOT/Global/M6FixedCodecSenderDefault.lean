import EchoOT.BatchOT.Global.M6FixedCodecDefaults

namespace EchoOT.BatchOT.Global.M6FixedCodec
open Cslib Cslib.Crypto.Protocols.UC Cslib.Crypto.Protocols.UC.Quantum
open EchoOT.BatchOT EchoOT.BatchOTq M6NetworkCodecs M6NetworkPorts
open M6HonestQPTState (TapeFields rows recvCoins receiverPhase)
open M6HonestQPTFrame Turing.MultiTapeTM ComputableInPolyTime

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2500000

namespace DefaultWord

def ofConst {A : Type} (a : BitCode A) (x : A) : DefaultWord (fun _ => a) :=
  ⟨fun _ => x,const (word a x)⟩

noncomputable def row {F : ℕ → Params} {A : ℕ → Type} {a : ∀ k, BitCode (A k)}
    (x : DefaultWord a) (n : ComputableInPolyTime (fun k => Fintype.card (F k).Row) encUnary encUnary) :
    DefaultWord (fun k => rows (F k) (a k)) :=
  (x.vector n).transfer _

noncomputable def both {A : ℕ → Type} {a : ∀ k, BitCode (A k)} (x : DefaultWord a) :
    DefaultWord (fun k => M6SimQPT.both (a k)) :=
  (x.vector (const 2)).transfer _

noncomputable def codec {A : ℕ → Type} {a : ∀ k, BitCode (A k)}
    (x : DefaultWord a) (k : ℕ) : WordCodec (A k) :=
  M6HonestQPTState.wordCodec (a k) (x.val k)

end DefaultWord

variable {F : ℕ → Params} {T : ∀ k, TapeFields (F k)} {D : ∀ k, Fields (F k)}

/-- A default typed state is built from valid scalar defaults and fixed zero
tags. There is no search through any composite state space. -/
noncomputable def senderDefault (w : FieldWidths F D T)
    (key : DefaultWord (fun k => (F k).keyCode)) (pad : DefaultWord (fun k => (F k).padCode))
    (keygen : DefaultWord (fun k => (T k).keygen))
    (seed : DefaultWord (fun k => (F k).seedCode)) (outSeed : DefaultWord (fun k => (D k).outSeed)) :
    DefaultWord (fun k => senderPrefix (F k) (T k) (D k)) := by
  let bits := (DefaultWord.ofConst zmod2Code 0).row (F := F) w.rows
  let kc := keygen.row (F := F) w.rows
  let padRow := pad.row (F := F) w.rows
  let n := (key.prod (pad.both.prod pad.both)).row (F := F) w.rows
  let f1 := (key.prod (pad.vector (const 2))).row (F := F) w.rows
  let s : DefaultWord (fun k => senderCoins (F k) (T k) (D k)) :=
    (bits.prod (kc.prod (n.prod (seed.prod outSeed)))).transfer _
  let r : DefaultWord (fun k => recvCoins (F k) (T k) (D k)) :=
    (bits.prod (kc.prod (padRow.prod (padRow.prod (seed.prod outSeed))))).transfer _
  let ph : DefaultWord (fun k => receiverPhase (F k) (D k)) :=
    ⟨fun _ => .start, ((bitsReplicate false).comp (phase_width w)).of_enc_eq fun k => by
      change encBits (List.ofFn ((receiverPhase (F k) (D k)).enc .start)) = encBits _
      rw [M6HonestQPTState.initialPhase_zero,List.ofFn_const]
      rfl⟩
  let mail := DefaultWord.none (message_width w)
  let c := DefaultWord.none (choices_width w)
  let m : DefaultWord (fun k => senderMemory (F k) (T k) (D k)) :=
    (r.prod (f1.prod (c.prod (ph.prod (mail.prod mail))))).transfer _
  exact s.prod m

end EchoOT.BatchOT.Global.M6FixedCodec
