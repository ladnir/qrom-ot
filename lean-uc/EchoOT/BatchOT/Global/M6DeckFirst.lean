import EchoOT.BatchOT.Global.M6DeckRowKeys

/-! # Extracting the three input fields for the test's first flight -/

noncomputable section
namespace EchoOT.BatchOT.Global.M6Rows
open Cslib Cslib.Quantum Cslib.Crypto.Protocols.UC Cslib.Crypto.Protocols.UC.Quantum
open EchoOT.BatchOTq Compact AuthenticatedLayout M6NetworkPorts M6SetupWords
open Turing.MultiTapeTM ComputableInPolyTime M6Fixed
open M6HonestQPTOrder M6HonestQPTAddrWord M6HonestQPTRecord M6HonestQPTField
open M6SimQPT (mainWord encode_readAddress packedReadAddress_ppt)
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 750000

variable {Sid : Type} [Session Sid] {F : ℕ → Params} {D : ∀ k, M6NetworkCodecs.Fields (F k)}
    {X : Type} {enc : X ↪ List Bool} {k : X → ℕ}

open M6PartyUniform M6HonestQPTState M6FixedCodec
open EchoOT.BatchOT.CorruptSender.Lattice EchoOT.BatchOT.FS.KeyMemory
open M6HonestQPTFrame (FieldWidths FieldValidity)
open M6SimQPT (nonce both)
variable {matrix : ∀ k, BitCode (F k).RowPub}
  {port : M6Sender.KeyReplyPort F} {T : ∀ k, TapeFields (F k)}
  [∀ k, Nonempty (F k).Row] {ch : ∀ x, Challenge (F (k x))}

theorem splitAppend {l r : X → List Bool}
    (hw : ComputableInPolyTime (fun x => (l x).length) enc encUnary)
    (hv : ComputableInPolyTime (fun x => l x ++ r x) enc encBits) :
    ComputableInPolyTime l enc encBits ∧ ComputableInPolyTime r enc encBits :=
  ⟨(bitsTakeWithInput hv hw).of_enc_eq fun _ => congrArg encBits List.take_left.symm,
   (bitsDropWithInput hv hw).of_enc_eq fun _ => congrArg encBits List.drop_left.symm⟩

omit [∀ k, Nonempty (F k).Row] in
theorem nonceWidth (t : FieldWidths F D T) :
    HasWidth (fun k => nonce (F k)) := by
  have h : HasWidth (fun k => both (F k).padCode) := width_pi t.pad (const 2)
  exact width_pi (width_prod t.key (width_prod h h)) t.rows

theorem first_ppt (sid : Sid) (w : WriteFields F D)
    (t : FieldWidths F D T) (p : ChallengeCode matrix port)
    (g : M6HonestQPTField.Crypto F D T)
    (hk : ComputableInPolyTime k enc encUnary)
    (hc : ComputableInPolyTime (fun x => word (challenge (F (k x)) (matrix (k x))) (ch x))
      enc encBits)
    {d : ∀ x, Coins (F (k x))}
    (hd : ComputableInPolyTime (fun x =>
      word (senderCoins (F (k x)) (T (k x)) (D (k x))) (d x)) enc encBits) :
    ComputableInPolyTime (fun x =>
      encList (entryEnc (F (k x)) sid) (firstWrites (d x) (ch x))) enc encBits := by
  have hb : HasWidth (fun k => rows (F k) zmod2Code) := width_pi (const _) t.rows
  have hkc : HasWidth (fun k => rows (F k) (T k).keygen) := width_pi t.keygen t.rows
  simp only [word_senderCoins] at hd
  obtain ⟨h₁,rest⟩ := splitAppend (by simp only [length_word]; exact hb.comp hk) hd
  obtain ⟨h₂,rest'⟩ := splitAppend (by simp only [length_word]; exact hkc.comp hk) rest
  obtain ⟨h₃,_⟩ := splitAppend (by simp only [length_word]; exact (nonceWidth t).comp hk) rest'
  exact nonce_write_ppt (n := fun x => (d x).n)
    (K := fun x i a => if a = (d x).b i then
      (F (k x)).pubKey (ch x i).1 ((d x).kc i) else (ch x i).2)
    sid w t hk h₃ (rowKeys (ch := ch) (b := fun x => (d x).b)
      (kc := fun x => (d x).kc) t p g hk hc h₁ h₂)

end EchoOT.BatchOT.Global.M6Rows
