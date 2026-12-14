import QromOT.Efficiency.Reduction.Codec.Party

namespace QromOT.BatchOT.Global.CertifiedFixedCodec

open Cslib Cslib.Crypto.Protocols.UC Cslib.Crypto.Protocols.UC.Quantum
open QromOT.BatchOT QromOT.BatchOTq CertifiedNetworkCodecs CertifiedNetworkPorts CertifiedPartyUniform
open HonestQPTState (TapeFields recvCoins receiverPhase)
open HonestQPTFrame


set_option backward.isDefEq.respectTransparency false

variable {P : Params}

private theorem slice_prefix (pre x rest : Word) (n : ℕ) (h : n ≤ x.length) :
    slice (pre ++ x ++ rest) pre.length n = x.take n := by
  simp [slice,List.append_assoc,List.take_append_of_le_length h]

private theorem prefix_word (T : TapeFields P) (D : Fields P) (d : FS.KeyMemory.Coins P) (m : FS.KeyMemory.Memory P) :
    word (senderPrefix P T D) (d,m) =
      ((word (senderCoins P T D) d ++ word (recvCoins P T D) m.coins) ++
        word (flight1Code P) m.keys) ++ word (option (choice P)) m.choice ++
      (((word (receiverPhase P D) m.phase ++ word (realReply P D) m.fromReceiver)) ++
        word (realReply P D) m.fromSender) := by
  simp only [senderPrefix,senderMemory,word_prod,word_transfer,Equiv.coe_fn_mk,List.append_assoc]
  rfl

theorem senderPartyWord_exact (T : TapeFields P) (D : Fields P) (d : FS.KeyMemory.Coins P) (m : FS.KeyMemory.Memory P)
    (i : Fin 2) (x : BatchInput P) :
    senderPartyWord T D (word (senderPrefix P T D) (d,m)) (word (partyRequest P D) (i,x)) =
      let r := FS.KeyMemory.partyCall i x m
      (word (partyReply P D) r.1,word (senderPrefix P T D) (d,r.2)) := by
  let pre : Word := (word (senderCoins P T D) d ++ word (recvCoins P T D) m.coins) ++
    word (flight1Code P) m.keys
  let cw : Word := word (option (choice P)) m.choice
  let pw : Word := word (receiverPhase P D) m.phase
  let box : Word := word (realReply P D) m.fromReceiver ++ word (realReply P D) m.fromSender
  have hpre : pre.length = senderChoiceOffset T D := by simp [pre,word_length,senderChoiceOffset,Nat.add_assoc]
  have hcw : cw.length = 1 + (choice P).width := by simp [cw,word_length,option_width]
  have hnone : word (partyReply P D) none = List.replicate (partyReply P D).width false :=
    word_option_none _
  have hw : word (senderPrefix P T D) (d,m) = pre ++ cw ++ (pw ++ box) := by
    simpa only [pre,cw,pw,box,List.append_assoc] using prefix_word T D d m
  rcases fin_two_cases i with rfl | rfl
  · rw [show word (partyRequest P D) (0,x) = false :: word (batchInput P D) x by
      rw [partyRequest,word_prod]; rfl]
    simp [senderPartyWord,FS.KeyMemory.partyCall,hnone]
  · rw [show word (partyRequest P D) (1,x) = true :: word (batchInput P D) x by
      rw [partyRequest,word_prod]; rfl]
    have hchoice : slice (word (senderPrefix P T D) (d,m)) (senderChoiceOffset T D) 1 =
        cw.take 1 := by
      rw [hw,← hpre]
      exact slice_prefix pre cw (pw ++ box) 1 (by omega)
    have hi : (1 : Fin 2) ≠ 0 := by decide
    have htag (j : Fin 3) (a : Word) : slice (true :: (tagWord j ++ a)) 1 2 = tagWord j := by
      have hj : (tagWord j).length = 2 := rfl
      change (tagWord j ++ a).take 2 = tagWord j
      rw [← hj,List.take_append_of_le_length le_rfl,List.take_length]
    simp only [senderPartyWord,List.take_succ_cons,List.take_zero,ite_true,
      FS.KeyMemory.partyCall,hi,ite_false]
    cases x with
    | send x =>
      obtain ⟨tail,h⟩ := senderSendRequest D x
      rw [h]
      have h01 : tagWord (0 : Fin 3) ≠ tagWord (1 : Fin 3) := by decide
      have h02 : tagWord (0 : Fin 3) ≠ tagWord (2 : Fin 3) := by decide
      simp only [htag,h01,h02,false_and,ite_false,hnone]
    | choose x =>
      obtain ⟨tail,h⟩ := senderChoiceRequest D x
      rw [h]
      have hslice : slice (true :: (tagWord (1 : Fin 3) ++ word (choice P) x ++ tail))
          3 (choice P).width = word (choice P) x := by
        change slice ([true] ++ tagWord (1 : Fin 3) ++ word (choice P) x ++ tail) _ _ = _
        simpa only [word_length, show ([true] ++ tagWord (1 : Fin 3)).length = 3 from rfl] using
          slice_append ([true] ++ tagWord (1 : Fin 3)) (word (choice P) x) tail
      cases hc : m.choice with
      | none =>
        have hc' : cw.take 1 = [false] := by
          simp [cw,hc,word_option_none,option_width,List.replicate_add]
        have put' : put (word (senderPrefix P T D) (d,m)) (senderChoiceOffset T D)
            (1 + (choice P).width) (true :: word (choice P) x) =
            word (senderPrefix P T D) (d,{m with choice := some x}) := by
          rw [hw, ← hpre, ← hcw, put_exact, prefix_word, senderOptionSome]
          simp [pre,pw,box,List.append_assoc]
        rw [show slice (true :: (tagWord (1 : Fin 3) ++ word (choice P) x ++ tail)) 1 2 =
          tagWord (1 : Fin 3) from by simpa only [List.append_assoc] using (htag 1 (word (choice P) x ++ tail))]
        simp only [hchoice,hc',eq_self,and_self,ite_true,hslice,put',Option.isNone_none,hnone]
      | some y =>
        have hc' : cw.take 1 = [true] := by simp [cw,hc,senderOptionSome]
        have h12 : tagWord (1 : Fin 3) ≠ tagWord (2 : Fin 3) := by decide
        have ht : slice (true :: (tagWord (1 : Fin 3) ++ word (choice P) x ++ tail)) 1 2 =
            tagWord (1 : Fin 3) := by simpa only [List.append_assoc] using (htag 1 (word (choice P) x ++ tail))
        simp only [ht,hchoice,hc',h12,Option.isNone_some,Bool.true_eq_false,Bool.false_eq_true,eq_self,
          and_false,false_and,ite_false,hnone,List.cons.injEq]
    | query =>
      obtain ⟨tail,h⟩ := senderPollRequest D
      rw [h]
      have hp : ∀ n : ℕ, slice (word (senderPrefix P T D) (d,m))
          (senderChoiceOffset T D + (1 + (choice P).width)) n =
            (pw ++ box).take n := by
        intro n
        rw [hw,← hpre,← hcw,← List.length_append]
        simp [slice]
      have h21 : tagWord (2 : Fin 3) ≠ tagWord (1 : Fin 3) := by decide
      simp only [htag,h21,false_and,ite_false,true_and,hp]
      cases hm : m.phase with
      | start | checking | waiting =>
        obtain ⟨e,he⟩ := senderPhaseTag D m.phase
        have ne : (pw ++ box).take 2 ≠ tagWord (3 : Fin 4) := by
          simp [pw,he,hm,tagWord,BitCode.natBits]; decide
        simp only [ne,ite_false,hnone]
      | done o =>
        obtain ⟨pad,hpad⟩ := senderDonePhase D o
        have ht : (pw ++ box).take 2 = tagWord (3 : Fin 4) := by
          rw [show pw = word (receiverPhase P D) (.done o) by rw [← hm]]
          rw [hpad]
          simp [tagWord,List.append_assoc]
        have ho : slice (word (senderPrefix P T D) (d,m))
            (senderChoiceOffset T D + (1 + (choice P).width) + 2)
            ((partyReply P D).width - 1) = (word (partyReply P D) (some o)).drop 1 := by
          rw [hw,← hpre,← hcw,← List.length_append]
          have hpw : pw = word (receiverPhase P D) (.done o) := by rw [← hm]
          rw [hpw,hpad]
          rw [← show (tagWord (3 : Fin 4)).length = 2 from rfl,
            ← List.length_append, ← show ((word (partyReply P D) (some o)).drop 1).length =
                (partyReply P D).width - 1 by simp [word_length]]
          simpa only [List.append_assoc] using slice_append
            (pre ++ cw ++ tagWord (3 : Fin 4)) ((word (partyReply P D) (some o)).drop 1) (pad ++ box)
        simp only [ht,ite_true,ho]
        simp [partyReply,senderOptionSome]


end QromOT.BatchOT.Global.CertifiedFixedCodec
