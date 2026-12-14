import EchoOT.BatchOT.Global.M7FieldReplyPad

/-! Main-oracle reply validation at the emitted authenticated key. -/

noncomputable section
set_option backward.isDefEq.respectTransparency false
namespace EchoOT.BatchOT.Global.M7Field

open Cslib Cslib.Crypto.Protocols.UC Cslib.Crypto.Protocols.UC.Quantum
open Turing.MultiTapeTM ComputableInPolyTime
open FS.Growing38 EchoOT.BatchOTq M6PartyUniform
open M6NetworkPorts (word)
open M6HonestQPTAddrWord (addr addr_exact header place place_main_exact)
open M6HonestQPTRecord (keyWord)

variable (R : Row) {Sid : Type} [Session Sid]

theorem nativeWidth : ComputableInPolyTime (fun k => (params R k).w) encUnary encUnary :=
  answers_ppt

theorem answerWidth : ComputableInPolyTime (fun k => GlobalLayout.answerBits (params R k)) encUnary encUnary :=
  unary_max.comp ((nativeWidth R).prod (unary_max.comp (digest_ppt.prod (fieldWidths R).seed)))

theorem addressWidth : ComputableInPolyTime (fun k => GlobalLayout.addressBits (params R k) Sid) encUnary encUnary := by
  let c := fun (k : ℕ) (i : Fin 4) => BitCode.bits ((GlobalLayout.portIndex.symm i).inputBits (params R k))
  have hc : ∀ i, HasWidth (fun k => c k i) := by
    intro i
    fin_cases i
    · exact localWidths R
    · exact packetWidth R
    · exact flight1Width R
    · exact digestsWidth
  exact unary_add' (const Session.wire.width) (unary_add' (const 2) (maxWidth_ppt hc))

def domainHeader (_sid : Sid) (key : List Bool) : List Bool :=
  (key.drop (Session.wire (Sid := Sid).width + 2)).take 3

theorem domainHeader_exact (sid : Sid) (k : ℕ) (d : Dom) (x : (params R k).In d) :
    domainHeader sid (keyWord sid ⟨d,x⟩) = header d := by
  rw [← place_main_exact, ← addr_exact]
  have ho : (M6SimQPT.addressHeader sid .main).length = Session.wire (Sid := Sid).width + 2 := by
    simp [M6SimQPT.addressHeader, tagWord]
  have hi : (header d).length = 3 := List.length_ofFn
  unfold domainHeader place addr
  simp only [M6HonestQPTFrame.tag, List.append_assoc]
  rw [List.drop_left' ho, List.take_left' hi]

def replyShape (k : ℕ) (d : Dom) (raw : List Bool) : Bool :=
  decide (raw.length = (params R k).w) &&
    decide (raw.drop (replyCode R k (.inl d)).width =
      List.replicate ((params R k).w - (replyCode R k (.inl d)).width) false)

theorem replyShape_exact (k : ℕ) (d : Dom) (x : (params R k).In d) (raw : List Bool) :
    replyShape R k d raw = M6SimQPT.mainValid ⟨d,x⟩ raw := by
  apply Bool.eq_iff_iff.mpr
  change (decide _ && decide _) = true ↔ decide (raw ∈ Set.range (M6SimQPT.mainWord ⟨d,x⟩)) = true
  rw [Bool.and_eq_true, decide_eq_true_eq, decide_eq_true_eq, decide_eq_true_eq, Set.mem_range]
  constructor
  · rintro ⟨hlen, hdrop⟩
    let c := replyCode R k (.inl d)
    have htake : (raw.take c.width).length = c.width := by
      rw [List.length_take, hlen, Nat.min_eq_left (mainReply_le R k d)]
    obtain ⟨y,hy⟩ := replyFull R k (.inl d) (M6SetupWords.getWord c.width (raw.take c.width))
    have hy' : word c y = raw.take c.width := (congrArg List.ofFn hy).trans (ofFn_getWord htake)
    refine ⟨y,?_⟩
    rw [mainReply, hy', ← hdrop, List.take_append_drop]
  · rintro ⟨y,rfl⟩
    rw [mainReply]
    refine ⟨?_, ?_⟩
    · rw [List.length_append, length_word, List.length_replicate, Nat.add_sub_of_le (mainReply_le R k d)]
    · rw [List.drop_left' (length_word _ _)]

def validMain (sid : Sid) (k : ℕ) (key raw : List Bool) : Bool :=
  (List.finRange 8).any fun i => decide (domainHeader sid key = header (addrDomEquiv.symm i)) &&
    replyShape R k (addrDomEquiv.symm i) raw

private theorem header_injective : Function.Injective header := by
  intro a b h
  cases a <;> cases b <;> first | rfl | contradiction

theorem validMain_exact (sid : Sid) (k : ℕ) (x : (params R k).Addr) (raw : List Bool) :
    validMain R sid k (keyWord sid x) raw = M6SimQPT.mainValid x raw := by
  rcases x with ⟨d,x⟩
  rw [← replyShape_exact R k d x]
  apply Bool.eq_iff_iff.mpr
  rw [validMain, List.any_eq_true, domainHeader_exact]
  constructor
  · rintro ⟨i,_,hi⟩
    rw [Bool.and_eq_true, decide_eq_true_eq] at hi
    simpa only [← header_injective hi.1] using hi.2
  · intro h
    exact ⟨addrDomEquiv d, List.mem_finRange _, by simpa using h⟩

theorem validMain_ppt (sid : Sid) :
    ComputableInPolyTime (fun p : ℕ × List Bool × List Bool => validMain R sid p.1 p.2.1 p.2.2)
      (encProd encUnary (encProd encBits encBits)) encBool := by
  let e := encProd encUnary (encProd encBits encBits)
  have hk := ComputableInPolyTime.fst encUnary (encProd encBits encBits)
  have hkey := (ComputableInPolyTime.snd encUnary (encProd encBits encBits)).fst'
  have hraw := (ComputableInPolyTime.snd encUnary (encProd encBits encBits)).snd'
  have hheader := bitsTakeWithInput
    (bitsDropWithInput hkey (const (Session.wire (Sid := Sid).width + 2))) (const 3)
  have hwidth := (nativeWidth R).comp hk
  have hlen := decide_eq' (length_bits_comp hraw) hwidth
  have h (l : List (Fin 8)) : ComputableInPolyTime
      (fun p : ℕ × List Bool × List Bool => l.any fun i =>
        decide (domainHeader sid p.2.1 = header (addrDomEquiv.symm i)) &&
          replyShape R p.1 (addrDomEquiv.symm i) p.2.2) e encBool := by
    induction l with
    | nil => exact const false
    | cons i l ih =>
      let d := addrDomEquiv.symm i
      have hw := (replyWidth R (.inl d)).comp hk
      have ht := decide_eq' hheader (const (header d))
      have hp := decide_eq' (bitsDropWithInput hraw hw)
        ((bitsReplicate false).comp (unary_sub' hwidth hw))
      exact (ht.bool_and' (hlen.bool_and' hp)).bool_or' ih
  exact h (List.finRange 8)

/-- The fixed default table has the all-zero native word at every address. -/
def readFallback (k : ℕ) : (params R k).Table := fun x =>
  Classical.choose (replyFull R k (.inl x.1) fun _ => false)

theorem readFallback_exact (k : ℕ) (x : (params R k).Addr) :
    M6SimQPT.mainWord x (readFallback R k x) = List.replicate (params R k).w false := by
  rcases x with ⟨d,x⟩
  have h := Classical.choose_spec (replyFull R k (.inl d) fun _ => false)
  rw [mainReply]
  change List.ofFn ((replyCode R k (.inl d)).enc (readFallback R k ⟨d,x⟩)) ++ _ = _
  change List.ofFn ((replyCode R k (.inl d)).enc (Classical.choose _)) ++ _ = _
  rw [h, List.ofFn_const, ← List.replicate_add, Nat.add_sub_of_le (mainReply_le R k d)]

def readFields (sid : Sid) : M6HonestQPTReadWord.ReadFields (params R) sid where
  fallback := readFallback R
  fallbackWord k _ := List.replicate (params R k).w false
  valid := validMain R sid
  fallback_ppt := (bitsReplicate false).comp ((nativeWidth R).comp (ComputableInPolyTime.fst _ _))
  valid_ppt := validMain_ppt R sid
  fallback_exact k x := (readFallback_exact R k x).symm
  valid_exact := validMain_exact R sid
  addressWidth := addressWidth R
  answerWidth := answerWidth R
  nativeWidth := nativeWidth R

end EchoOT.BatchOT.Global.M7Field
