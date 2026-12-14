import EchoOT.BatchOT.Global.M6HonestQPTTape

/-! Strict packed extraction of a row's receiver coins. -/

noncomputable section
namespace EchoOT.BatchOT.Global.M6HonestQPTFrame

open Cslib Cslib.Crypto.Protocols.UC Cslib.Crypto.Protocols.UC.Quantum
open EchoOT.BatchOTq M6NetworkCodecs M6HonestQPTState M6PartyUniform
open Turing.MultiTapeTM ComputableInPolyTime

variable {F : ℕ → Params} {D : ∀ k, Fields (F k)} {T : ∀ k, TapeFields (F k)}
variable {α : Type} {input : α ↪ Word} {k j : α → ℕ} {tape : α → Word}

theorem tapeRow_lift {X : ℕ → Type} {c : ∀ k, BitCode (X k)} (w : HasWidth c)
    (hk : ComputableInPolyTime k input encUnary)
    (hj : ComputableInPolyTime j input encUnary) (ht : ComputableInPolyTime tape input encBits) :
    ComputableInPolyTime (fun a => tapeRow (c (k a)) (tape a) (j a)) input encBits :=
  slice_lift ht (unary_mul' hj (w.comp hk)) (w.comp hk)

theorem recvBit_lift (w : FieldWidths F D T) (hk : ComputableInPolyTime k input encUnary)
    (hj : ComputableInPolyTime j input encUnary) (ht : ComputableInPolyTime tape input encBits) :
    ComputableInPolyTime (fun a => recvBit (F (k a)) (tape a) (j a)) input encBits := by
  have h : HasWidth (fun q => rows (F q) zmod2Code) := width_pi (ComputableInPolyTime.const 1) w.rows
  exact tapeRow_lift (c := fun _ => zmod2Code) (ComputableInPolyTime.const 1) hk hj
    (bitsTakeWithInput ht (h.comp hk))

theorem recvKey_lift (w : FieldWidths F D T) (hk : ComputableInPolyTime k input encUnary)
    (hj : ComputableInPolyTime j input encUnary) (ht : ComputableInPolyTime tape input encBits) :
    ComputableInPolyTime (fun a => recvKey (T (k a)) (tape a) (j a)) input encBits := by
  have h : HasWidth (fun q => rows (F q) zmod2Code) := width_pi (ComputableInPolyTime.const 1) w.rows
  exact tapeRow_lift w.keygen hk hj (slice_lift ht (h.comp hk) ((width_pi w.keygen w.rows).comp hk))

theorem recvPad_lift (w : FieldWidths F D T) (other : Bool)
    (hk : ComputableInPolyTime k input encUnary)
    (hj : ComputableInPolyTime j input encUnary) (ht : ComputableInPolyTime tape input encBits) :
    ComputableInPolyTime (fun a => recvPad (T (k a)) (tape a) (j a) other) input encBits := by
  have h : HasWidth (fun q => rows (F q) zmod2Code) := width_pi (ComputableInPolyTime.const 1) w.rows
  have hp : HasWidth (fun q => rows (F q) (F q).padCode) := width_pi w.pad w.rows
  have hk' : HasWidth (fun q => rows (F q) (T q).keygen) := width_pi w.keygen w.rows
  have ho : ComputableInPolyTime
      (fun a => if other then (rows (F (k a)) (F (k a)).padCode).width else 0) input encUnary :=
    (ComputableInPolyTime.const (encOut := encBool) other).ite (hp.comp hk) (ComputableInPolyTime.const 0)
  exact tapeRow_lift w.pad hk hj
    (slice_lift ht (unary_add' (unary_add' (h.comp hk) (hk'.comp hk)) ho) (hp.comp hk))

end EchoOT.BatchOT.Global.M6HonestQPTFrame
