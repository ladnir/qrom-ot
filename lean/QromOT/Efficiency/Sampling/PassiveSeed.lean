import QromOT.Efficiency.Honest.Place
import QromOT.Efficiency.Sampling.PassiveRows
import QromOT.Efficiency.Reduction.Codec.PartyTags

/-! # The optional Fiat–Shamir challenge write in the passive test -/

noncomputable section
namespace QromOT.BatchOT.Global.CertifiedRows
open Cslib Cslib.Quantum Cslib.Crypto.Protocols.UC Cslib.Crypto.Protocols.UC.Quantum
open QromOT.BatchOTq Compact AuthenticatedLayout CertifiedNetworkPorts CertifiedSetupWords
open Turing.MultiTapeTM ComputableInPolyTime CertifiedFixed
open HonestQPTOrder HonestQPTAddrWord HonestQPTRecord HonestQPTField
open SimQPT (mainWord encode_readAddress packedReadAddress_ppt)
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 750000

variable {Sid : Type} [Session Sid] {F : ℕ → Params} {D : ∀ k, CertifiedNetworkCodecs.Fields (F k)}
    {X : Type} {enc : X ↪ List Bool} {k : X → ℕ}

open CertifiedPartyUniform HonestQPTState CertifiedFixedCodec
open QromOT.BatchOT.CorruptSender.Lattice QromOT.BatchOT.FS.KeyMemory
open HonestQPTFrame (FieldWidths FieldValidity)
open SimQPT (nonce both)

open QromOT.BatchOT.FS
open SimQPT (digestCode)
variable {P : Params} {T : ∀ k, TapeFields (F k)}

def seedWord (sid : Sid) (aw bw split : ℕ) (l : List Bool) : List Bool :=
  if l.take 1 = [true] then
    let a := (l.drop 1).take split
    let v := (l.drop 1).drop split
    Encoding.delimit (HonestQPTAddrWord.place sid .challenge aw a ++ v ++ List.replicate (bw-v.length) false)
  else []

theorem paddedSeed (Sid : Type) [Session Sid] (v : P.Seed) :
    List.ofFn (GlobalLayout.pad (Sid := Sid) .challenge (P := P) (code P.Seed v)) =
      word P.seedCode v ++ List.replicate (GlobalLayout.answerBits P - P.seedCode.width) false := by
  let n := GlobalLayout.answerBits P - P.seedCode.width
  let u := Fin.append (code P.Seed v) (fun _ : Fin n => false)
  have hle : P.seedCode.width ≤ GlobalLayout.answerBits P :=
    le_trans (Nat.le_max_right _ _) (Nat.le_max_right _ _)
  have h : P.seedCode.width + n = GlobalLayout.answerBits P := Nat.add_sub_of_le hle
  have he : List.ofFn (GlobalLayout.pad (Sid := Sid) .challenge (P := P) (code P.Seed v)) =
      List.ofFn u := by
    change List.ofFn (fun i => u (Fin.cast h.symm i)) = _
    apply List.ext_getElem
    · exact (List.length_ofFn.trans h.symm).trans List.length_ofFn.symm
    · intro i hi hj
      simp only [List.getElem_ofFn]
      rfl
  rw [he]
  simp only [u,List.ofFn_fin_append,List.ofFn_const]
  rfl

theorem seedWord_eq (sid : Sid) (p : ChallengePatch.Patch P) :
    seedWord sid (GlobalLayout.addressBits P Sid) (GlobalLayout.answerBits P)
      (P.wb + P.wb) (word (prefixPatch P) p) =
      encList (entryEnc P sid) (seedWrites p) := by
  rcases p with _ | ⟨x,v⟩
  · simp [prefixPatch,option_none_word,seedWord,List.replicate_succ,seedWrites]
  let c := (digestCode P).prod (digestCode P)
  have h : (word c x).length = P.wb + P.wb := length_word _ _
  change seedWord sid _ _ _ (word (CertifiedNetworkCodecs.option (c.prod P.seedCode)) (some (x,v))) = _
  rw [senderOptionSome,CertifiedFixedCodec.word_prod]
  simp only [seedWord,List.take_succ_cons,List.take_zero,ite_true,List.drop_succ_cons,List.drop_zero,
    ← h,List.take_left,List.drop_left,seedWrites,encList_cons]
  rw [length_word]
  have ha := place_exact (P := P) sid .challenge (code (Digests P) x)
  change Encoding.delimit (HonestQPTAddrWord.place sid .challenge _ (List.ofFn (code (Digests P) x)) ++
    word P.seedCode v ++ _) = _
  rw [ha,List.append_assoc,← paddedSeed Sid]
  change _ = Encoding.delimit (List.ofFn (Fin.append (encodeAddress sid (⟨.challenge,x⟩ : Key P))
    (encodeAnswer (Sid := Sid) (⟨.challenge,x⟩ : Key P) v))) ++ []
  rw [List.append_nil,List.ofFn_fin_append]
  rfl

theorem seedWord_ppt (sid : Sid) (t : FieldWidths F D T)
    (hk : ComputableInPolyTime k enc encUnary)
    (ha : ComputableInPolyTime (fun x => GlobalLayout.addressBits (F (k x)) Sid) enc encUnary)
    (hb : ComputableInPolyTime (fun x => GlobalLayout.answerBits (F (k x))) enc encUnary)
    {p : ∀ x, ChallengePatch.Patch (F (k x))}
    (hp : ComputableInPolyTime (fun x => word (prefixPatch (F (k x))) (p x)) enc encBits) :
    ComputableInPolyTime (fun x => encList (entryEnc (F (k x)) sid) (seedWrites (p x))) enc encBits := by
  have test := ComputableInPolyTime.decide_eq' (encB := encBits)
    (bitsTakeWithInput hp (const 1)) (const [true])
  have split := unary_add' (t.digest.comp hk) (t.digest.comp hk)
  have data := bitsDropWithInput hp (const 1)
  have addr := place_lift sid .challenge ha (bitsTakeWithInput data split)
  have val := bitsDropWithInput data split
  have pad := (bitsReplicate false).comp (unary_sub' hb (length_bits.comp val))
  have cell := ComputableInPolyTime.delimit.comp (bitsAppend (bitsAppend addr val) pad)
  refine (test.ite cell (const [])).of_enc_eq ?_
  intro x
  rw [← seedWord_eq]
  simp only [seedWord,decide_eq_true_eq,Function.comp_apply]

end QromOT.BatchOT.Global.CertifiedRows
