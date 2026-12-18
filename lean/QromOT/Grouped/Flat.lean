module

public import QromOT.Grouped.Schedule

/-! # Exact deterministic network transitions at the current table -/

@[expose] public noncomputable section
namespace QromOT.BatchOT.Grouped.Shape

open QromOT.BatchOTq

variable {P : Params} {S : Shape P} (T : S.Table)

def senderAt (st : S.Memory) : S.Step :=
  match st.fromReceiver, st.delta, st.sent with
  | some (.keys k), none, false =>
    let R := respond T st.s k
    let m := some (Message.response R.1)
    (m,{st with delta := some R.2, fromSender := m})
  | some (.correction u), some δ, false =>
    match st.pairs with
    | some M =>
      let m := some (Message.payload (send T st.s M δ u))
      (m,{st with sent := true, fromSender := m})
    | none => (none,st)
  | _,_,_ => (none,st)

def receiverAt (start : Bool) (st : S.Memory) : S.Step :=
  match st.phase, st.fromSender with
  | .start, _ => if start then
      let k := first T st.r
      let m := some (Message.keys k)
      (m,{st with phase := .checking (T ⟨.first,k⟩), fromReceiver := m})
    else (none,st)
  | .checking d, some (.response R) =>
    match st.choice with
    | none => (none,st)
    | some σ =>
      match verify T st.r d R with
      | none => (none,{st with phase := .done .aborted})
      | some x =>
        let m := some (Message.correction (correct st.r σ x))
        (m,{st with phase := .waiting x, fromReceiver := m})
  | .waiting x, some (.payload Y) =>
    match st.choice with
    | none => (none,st)
    | some σ =>
      (none,{st with phase := .done (.delivered (receive T st.r σ x Y))})
  | _,_ => (none,st)

def networkAt (C : Finset (Fin 2)) (q : S.Schedule) (st : S.Memory) : S.Step :=
  match q with
  | .deliver i => if i ∈ C then (none,st) else
      if i = 0 then senderAt T st else receiverAt T true st
  | .read i => (if i = 0 then st.fromSender else st.fromReceiver,st)
  | .inject i m =>
    if i ∉ C then (none,st) else
    if i = 0 then
      let st' := {st with fromSender := some m}
      if 1 ∈ C then (none,st') else receiverAt T false st'
    else
      let st' := {st with fromReceiver := some m}
      if 0 ∈ C then (none,st') else senderAt T st'

variable [LocalCodec S.codec]

theorem sender_returns (st : S.Memory) :
    Reads.Returns T (senderStep st) (senderAt T st) := by
  unfold senderStep senderAt
  cases st.fromReceiver with
  | none => exact Reads.done T _
  | some msg =>
    cases msg <;> cases st.delta <;> cases st.sent <;> try exact Reads.done T _
    · exact (Reads.reply_returns T _ _).bind (Reads.done T _)
    · cases st.pairs
      · exact Reads.done T _
      · exact (Reads.payload_returns T _ _ _ _).bind (Reads.done T _)

theorem receiver_returns (start : Bool) (st : S.Memory) :
    Reads.Returns T (receiverStep start st) (receiverAt T start st) := by
  unfold receiverStep receiverAt
  cases st.phase with
  | start =>
    cases start
    · exact Reads.done T _
    · exact (Reads.start_returns T _).bind (Reads.done T _)
  | done => exact Reads.done T _
  | checking d =>
    cases st.fromSender with
    | none => exact Reads.done T _
    | some msg =>
      cases msg <;> try exact Reads.done T _
      cases st.choice
      · exact Reads.done T _
      · rename_i R σ
        refine (Reads.check_returns T _ _ _).bind ?_
        dsimp only
        cases verify T st.r d R <;> exact Reads.done T _
  | waiting =>
    cases st.fromSender with
    | none => exact Reads.done T _
    | some msg =>
      cases msg <;> try exact Reads.done T _
      cases st.choice
      · exact Reads.done T _
      · exact (Reads.finish_returns T _ _ _ _).bind (Reads.done T _)

theorem network_returns (C : Finset (Fin 2)) (q : S.Schedule) (st : S.Memory) :
    Reads.Returns T (network C q st) (networkAt T C q st) := by
  cases q <;> simp only [network, networkAt] <;> split_ifs <;>
    first | exact Reads.done T _ | exact sender_returns T _ | exact receiver_returns T _ _

end QromOT.BatchOT.Grouped.Shape
