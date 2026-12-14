import QromOT.Efficiency.Honest.Requests

/-! Header and message projections of the real schedule request word. -/

noncomputable section
set_option backward.isDefEq.respectTransparency false
namespace QromOT.BatchOT.Global.HonestQPTSchedule

open Cslib Cslib.Crypto.Protocols.UC Cslib.Crypto.Protocols.UC.Quantum
open QromOT.BatchOTq CertifiedNetworkPorts CertifiedNetworkCodecs HonestQPTState HonestQPTFrame
open ReceiverRuntime (Schedule)

variable {P : Params}

private def ScheduleFields (P : Params) : Fin 3 → Type := ![Fin 2,Fin 2 × FS.Message P,Fin 2]

private def bodyCode (D : Fields P) : (i : Fin 3) → BitCode (ScheduleFields P i) :=
  Fin.cases partyIndex (Fin.cases (partyIndex.prod (message P D))
    (Fin.cases partyIndex (fun i => nomatch i)))

def header (q : List Bool) : List Bool := q.take 2
def party (q : List Bool) : Bool := (q.drop 2).headD false
def contents (D : Fields P) (q : List Bool) : List Bool := slice q 3 (message P D).width

private theorem partyIndex_word (i : Fin 2) : word partyIndex i = [decide (i = 1)] := by
  fin_cases i <;> decide

private theorem deliver_word (D : Fields P) (i : Fin 2) :
    ∃ tail, word (schedule P D) (.deliver i) = [false,false,decide (i = 1)] ++ tail := by
  change ∃ tail, word (BitCode.tagged (bodyCode D)) ⟨(0 : Fin 3),i⟩ = _
  rw [CertifiedPartyUniform.word_tagged (A := fun _ => bodyCode D) 0 0 i]
  have ht : CertifiedPartyUniform.tagWord (0 : Fin 3) = [false,false] := by decide
  rw [ht]
  change ∃ tail, [false,false] ++ word partyIndex i ++ _ = _
  rw [partyIndex_word]
  exact ⟨_,rfl⟩

private theorem read_word (D : Fields P) (i : Fin 2) :
    ∃ tail, word (schedule P D) (.read i) = [false,true,decide (i = 1)] ++ tail := by
  change ∃ tail, word (BitCode.tagged (bodyCode D)) ⟨(2 : Fin 3),i⟩ = _
  rw [CertifiedPartyUniform.word_tagged (A := fun _ => bodyCode D) 0 2 i]
  have ht : CertifiedPartyUniform.tagWord (2 : Fin 3) = [false,true] := by decide
  rw [ht]
  change ∃ tail, [false,true] ++ word partyIndex i ++ _ = _
  rw [partyIndex_word]
  exact ⟨_,rfl⟩

private theorem inject_word (D : Fields P) (i : Fin 2) (m : FS.Message P) :
    ∃ tail, word (schedule P D) (.inject i m) =
      [true,false,decide (i = 1)] ++ word (message P D) m ++ tail := by
  change ∃ tail, word (BitCode.tagged (bodyCode D)) ⟨(1 : Fin 3),(i,m)⟩ = _
  rw [CertifiedPartyUniform.word_tagged (A := fun _ => bodyCode D) 0 1 (i,m)]
  have ht : CertifiedPartyUniform.tagWord (1 : Fin 3) = [true,false] := by decide
  rw [ht]
  change ∃ tail, [true,false] ++ word (partyIndex.prod (message P D)) (i,m) ++ _ = _
  rw [CertifiedPartyUniform.word_prod,partyIndex_word]
  exact ⟨_,rfl⟩

theorem deliver_exact (D : Fields P) (i : Fin 2) :
    let w := word (schedule P D) (.deliver i)
    header w = [false,false] ∧ party w = decide (i = 1) := by
  obtain ⟨t,ht⟩ := deliver_word D i
  dsimp only
  rw [ht]
  exact ⟨rfl,rfl⟩

theorem read_exact (D : Fields P) (i : Fin 2) :
    let w := word (schedule P D) (.read i)
    header w = [false,true] ∧ party w = decide (i = 1) := by
  obtain ⟨t,ht⟩ := read_word D i
  dsimp only
  rw [ht]
  exact ⟨rfl,rfl⟩

theorem inject_exact (D : Fields P) (i : Fin 2) (m : FS.Message P) :
    let w := word (schedule P D) (.inject i m)
    header w = [true,false] ∧ party w = decide (i = 1) ∧ contents D w = word (message P D) m := by
  obtain ⟨t,ht⟩ := inject_word D i m
  dsimp only
  rw [ht]
  refine ⟨rfl,rfl,?_⟩
  simpa only [contents,CertifiedPartyUniform.length_word,List.length_cons,List.length_nil] using
    slice_append [true,false,decide (i = 1)] (word (message P D) m) t

end QromOT.BatchOT.Global.HonestQPTSchedule
