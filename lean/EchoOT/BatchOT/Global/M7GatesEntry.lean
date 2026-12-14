import EchoOT.BatchOT.Global.M7GatesAddress
import EchoOT.BatchOT.Global.M7RateWidths
import EchoOT.BatchOT.Global.M7FieldReplyPad
import EchoOT.BatchOT.Global.M6DeckPort

/-! # Strict validation of one typed write entry -/

noncomputable section
set_option backward.isDefEq.respectTransparency false
namespace EchoOT.BatchOT.Global.M7Gates

open Cslib Cslib.Crypto.Protocols.UC.Quantum EchoOT.BatchOTq FS.Growing38
open Turing.MultiTapeTM ComputableInPolyTime
open M6NetworkPorts (word)
open M6PartyUniform M6SetupWords AuthenticatedLayout

variable (R : Row) {Sid : Type} [Session Sid] (sid : Sid)

private def entryPrefix (i : ForeignSeed.Kind) : List Bool :=
  word (Session.wire (Sid := Sid)) sid ++ header i

private def entryBody (i : ForeignSeed.Kind) (p : SizedWord) : List Bool :=
  (p.2.drop (entryPrefix sid i).length).take (argCode (params R p.1) i).width

private def entryReply (i : ForeignSeed.Kind) (p : SizedWord) : List Bool :=
  (p.2.drop (GlobalLayout.addressBits (params R p.1) Sid)).take
    (M7Field.replyCode R p.1 i).width

private def entryFrame (i : ForeignSeed.Kind) (p : SizedWord) : List Bool :=
  frame Sid (params R p.1) i (word (Session.wire (Sid := Sid)) sid) (entryBody R sid i p) ++
    entryReply (Sid := Sid) R i p ++ List.replicate
      (GlobalLayout.answerBits (params R p.1) - (M7Field.replyCode R p.1 i).width) false

private def entryBranch (i : ForeignSeed.Kind) (p : SizedWord) : Bool :=
  inCode (word (argCode (params R p.1) i)) (entryBody R sid i p) &&
    (decide ((entryReply (Sid := Sid) R i p).length = (M7Field.replyCode R p.1 i).width) &&
      decide (p.2 = entryFrame R sid i p))

private theorem branch_ppt (i : ForeignSeed.Kind) :
    ComputableInPolyTime (entryBranch R sid i) encSizedWord encBool := by
  let hk := ComputableInPolyTime.fst encUnary encBits
  let hw := ComputableInPolyTime.snd encUnary encBits
  have ha := (argWidth R i).comp hk
  have hr := (M7Field.replyWidth R i).comp hk
  have haddr := (M7RateWidths.address R Sid).comp hk
  have hans := (M7RateWidths.answer R).comp hk
  have hb : ComputableInPolyTime (entryBody R sid i) encSizedWord encBits :=
    bitsTakeWithInput (bitsDropWithInput hw (const (entryPrefix sid i).length)) ha
  have hp : ComputableInPolyTime (entryReply (Sid := Sid) R i) encSizedWord encBits :=
    bitsTakeWithInput (bitsDropWithInput hw haddr) hr
  have hf : ComputableInPolyTime (entryFrame R sid i) encSizedWord encBits := by
    unfold entryFrame frame
    have hpad := (bitsReplicate false).comp
      (unary_sub' (unary_sub' (unary_sub' haddr (const (Session.wire (Sid := Sid)).width))
        (const (header i).length)) ha)
    exact bitsAppend (bitsAppend (bitsAppend (bitsAppend (bitsAppend (const _) (const _)) hb)
      hpad) hp) ((bitsReplicate false).comp (unary_sub' hans hr))
  exact ((argValidity R i).comp (hk.prod hb)).bool_and'
    ((decide_eq' (length_bits_comp hp) hr).bool_and' (decide_eq' hw hf))

private theorem entry_eq (k : ℕ) (i : ForeignSeed.Kind) (x : ForeignSeed.Arg (params R k) i)
    (y : ForeignSeed.Result (params R k) i) :
    entryEnc (params R k) sid ⟨key (params R k) i x, val (params R k) i x y⟩ =
      frame Sid (params R k) i (word (Session.wire (Sid := Sid)) sid) (word (argCode (params R k) i) x) ++
      (word (M7Field.replyCode R k i) y ++ List.replicate
        (GlobalLayout.answerBits (params R k) - (M7Field.replyCode R k i).width) false) := by
  change List.ofFn (Fin.append (encodeAddress sid (key (params R k) i x))
    (encodeAnswer (Sid := Sid) (key (params R k) i x) (val (params R k) i x y))) = _
  rw [List.ofFn_fin_append, frame_eq, M7Field.replyPadded]

private theorem branch_accept (k : ℕ) (i : ForeignSeed.Kind) (x : ForeignSeed.Arg (params R k) i)
    (y : ForeignSeed.Result (params R k) i) :
    entryBranch R sid i
      (k, entryEnc (params R k) sid ⟨key (params R k) i x, val (params R k) i x y⟩) = true := by
  let e := entryEnc (params R k) sid ⟨key (params R k) i x, val (params R k) i x y⟩
  have hE := entry_eq R sid k i x y
  have hF := frame_eq sid i x
  have hlen : (frame Sid (params R k) i (word (Session.wire (Sid := Sid)) sid)
      (word (argCode (params R k) i) x)).length = GlobalLayout.addressBits (params R k) Sid := by
    rw [← hF, List.length_ofFn]
  have hb : entryBody R sid i (k,e) = word (argCode (params R k) i) x := by
    unfold entryBody entryPrefix
    dsimp only
    dsimp only [e]
    rw [hE]
    simp [frame, List.append_assoc, ← length_word (argCode (params R k) i) x]
  have hr : entryReply (Sid := Sid) R i (k,e) = word (M7Field.replyCode R k i) y := by
    unfold entryReply
    dsimp only
    dsimp only [e]
    rw [hE, ← hlen]
    simp [← length_word (M7Field.replyCode R k i) y]
  change entryBranch R sid i (k,e) = true
  simp only [entryBranch, hb, hr, Bool.and_eq_true, decide_eq_true_eq]
  refine ⟨(M6PartyUniform.inCode_iff _ _).mpr ⟨x,rfl⟩, length_word _ _, ?_⟩
  simpa only [entryFrame, hb, hr, List.append_assoc] using hE

private theorem branch_sound (i : ForeignSeed.Kind) (p : SizedWord)
    (h : entryBranch R sid i p = true) : inCode (entryEnc (params R p.1) sid) p.2 = true := by
  simp only [entryBranch, Bool.and_eq_true, decide_eq_true_eq] at h
  obtain ⟨x,hx⟩ := (M6PartyUniform.inCode_iff _ _).mp h.1
  obtain ⟨y,hy⟩ := M7Field.replyFull R p.1 i (getWord _ (entryReply (Sid := Sid) R i p))
  have hy' : word (M7Field.replyCode R p.1 i) y = entryReply (Sid := Sid) R i p :=
    (congrArg List.ofFn hy).trans (ofFn_getWord h.2.1)
  simp only [M6SetupWords.inCode, decide_eq_true_eq]
  refine ⟨⟨key (params R p.1) i x, val (params R p.1) i x y⟩, ?_⟩
  rw [entry_eq, hx, hy', h.2.2]
  simp only [entryFrame, List.append_assoc]

theorem entryValid : ComputableInPolyTime (fun p : SizedWord =>
    inCode (entryEnc (params R p.1) sid) p.2) encSizedWord encBool := by
  classical
  let kinds : List ForeignSeed.Kind := (Finset.univ : Finset ForeignSeed.Kind).toList
  have h (l : List ForeignSeed.Kind) : ComputableInPolyTime
      (fun p : SizedWord => l.any (fun i => entryBranch R sid i p)) encSizedWord encBool := by
    induction l with
    | nil => exact const false
    | cons i l ih => exact (branch_ppt R sid i).bool_or' ih
  apply (h kinds).of_enc_eq
  intro p
  congr 1
  apply Bool.eq_iff_iff.mpr
  rw [List.any_eq_true, iff_comm]
  constructor
  · rintro ⟨i,_,hi⟩
    exact branch_sound R sid i p hi
  · intro hp
    rcases p with ⟨k,w⟩
    simp only [M6SetupWords.inCode, decide_eq_true_eq] at hp
    obtain ⟨⟨⟨port,x⟩,y⟩,hy⟩ := hp
    rw [← hy]
    cases port with
    | main =>
      rcases x with ⟨d,x⟩
      exact ⟨.inl d, by simp [kinds], branch_accept R sid k (.inl d) x y⟩
    | bind => exact ⟨.inr none, by simp [kinds], branch_accept R sid k (.inr none) x y⟩
    | first => exact ⟨.inr (some false), by simp [kinds], branch_accept R sid k (.inr (some false)) x y⟩
    | challenge => exact ⟨.inr (some true), by simp [kinds], branch_accept R sid k (.inr (some true)) x y⟩

end EchoOT.BatchOT.Global.M7Gates
