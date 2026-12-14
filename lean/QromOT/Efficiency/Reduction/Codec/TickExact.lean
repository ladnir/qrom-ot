import QromOT.Efficiency.Reduction.Codec.TickSlots

namespace QromOT.BatchOT.Global.CertifiedFixedCodec

open Cslib Cslib.Crypto.Protocols.UC Cslib.Crypto.Protocols.UC.Quantum
open QromOT.BatchOT QromOT.BatchOTq CertifiedNetworkCodecs CertifiedNetworkPorts CertifiedPartyUniform
open HonestQPTState (TapeFields receiverPhase)
open HonestQPTFrame

variable {P : Params}

private theorem pureId {X : Type} (x : X) : (pure x : Id X) = x := rfl
private theorem bindId {X Y : Type} (x : Id X) (f : X → Id Y) : x >>= f = f x := rfl

theorem senderTickWord_exact (T : TapeFields P) (D : Fields P)
    (d : FS.KeyMemory.Coins P) (m : FS.KeyMemory.Memory P)
    (tab : P.Table) (bind : P.BindTable) (hash : FS.Hashes P)
    (start : Bool) (first : Word → Word) (onResponse onPayload : Word → Word × Word)
    (hfirst : first (word (flight1Code P) m.keys) = HonestQPTField.VecWord P.wb (hash.first m.keys))
    (hresp : ∀ dig f σ, m.phase = .checking dig → m.fromSender = some (.response f) →
      m.choice = some σ →
      onResponse (word (senderPrefix P T D) (d,m)) =
        let r := FS.KeyMemory.checked m (receiverOn tab bind (FS.KeyMemory.atResponse m
          (hash.challenge (dig,bind f.1)) (bind f.1)) (.f4 f))
        (word (realReply P D) r.1,word (senderPrefix P T D) (d,r.2)))
    (hpay : ∀ lab Y σ, m.phase = .waiting lab → m.fromSender = some (.payload Y) →
      m.choice = some σ →
      onPayload (word (senderPrefix P T D) (d,m)) =
        let r := FS.KeyMemory.decoded m (receiverOn tab bind (FS.KeyMemory.atPayload m lab) (.f6 Y))
        (word (realReply P D) r.1,word (senderPrefix P T D) (d,r.2))) :
    senderTickWord T D (word (senderPrefix P T D) (d,m)) start first onResponse onPayload =
      let r := FS.KeyMemory.tickAt tab bind hash start m
      (word (realReply P D) r.1,word (senderPrefix P T D) (d,r.2)) := by
  have hphase : 2 ≤ (receiverPhase P D).width := by change 2 ≤ 2 + _; omega
  have hrecv : 3 ≤ (realReply P D).width := by
    rw [realReply,option_width]
    change 3 ≤ 1 + (2 + _)
    omega
  have hc : 1 ≤ (option (choice P)).width := by rw [option_width]; omega
  have hn : word (realReply P D) none = List.replicate (realReply P D).width false := word_option_none _
  have hchoose : (word (option (choice P)) m.choice).take 1 =
      if m.choice.isSome then [true] else [false] := by
    cases m.choice
    · rw [word_option_none,List.take_replicate,Nat.min_eq_left hc]
      rfl
    · rw [senderOptionSome]
      rfl
  obtain ⟨tail,ht⟩ := senderPhaseTag D m.phase
  have phaseTag (a : Fin 4) : (tagWord a ++ tail).take 2 = tagWord a := by
    have hw : (tagWord a).length = 2 := rfl
    rw [← hw,List.take_append_of_le_length le_rfl,List.take_length]
  simp only [senderTickWord,senderPhasePrefix T D d m _ hphase,senderInPrefix T D d m _ hrecv,
    senderChoicePrefix T D d m _ hc,senderMessageTag,hchoose,ht]
  have t0 : tagWord (0 : Fin 4) = [false,false] := by decide
  have t1 : tagWord (1 : Fin 4) = [true,false] := by decide
  have t2 : tagWord (2 : Fin 4) = [false,true] := by decide
  have t3 : tagWord (3 : Fin 4) = [true,true] := by decide
  cases h : m.phase <;> simp only [phaseTag]
  · cases start <;> simp [t0,FS.KeyMemory.tickAt,FS.KeyMemory.tick,h,pureId,bindId,
      senderKeysSlot,hfirst,senderFirstResult_exact,FS.KeyMemory.setOut,hn]
  · rename_i dg
    cases hms : m.fromSender with
    | none => simp [t1,FS.KeyMemory.tickAt,FS.KeyMemory.tick,h,hms,pureId,hn]
    | some msg =>
      cases msg <;> simp [t1,FS.KeyMemory.tickAt,FS.KeyMemory.tick,h,hms,pureId,hn]
      rename_i f
      cases hs : m.choice with
      | none => simp only [ite_true,hn]
      | some σ => simp only [hresp dg f σ h hms hs,bindId,Option.some_ne_none,ite_false]
  · rename_i lab
    cases hms : m.fromSender with
    | none => simp [t2,FS.KeyMemory.tickAt,FS.KeyMemory.tick,h,hms,pureId,hn]
    | some msg =>
      cases msg <;> simp [t2,FS.KeyMemory.tickAt,FS.KeyMemory.tick,h,hms,pureId,hn]
      rename_i Y
      cases hs : m.choice with
      | none => simp [hs,receiverOn,FS.KeyMemory.atPayload,FS.KeyMemory.decoded,bindId,hn]
      | some σ => simp only [hpay lab Y σ h hms hs,bindId,Option.some_ne_none,ite_false]
  · simp [t3,FS.KeyMemory.tickAt,FS.KeyMemory.tick,h,pureId,hn]

end QromOT.BatchOT.Global.CertifiedFixedCodec
