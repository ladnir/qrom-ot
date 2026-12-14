import QromOT.Efficiency.Simulator.HonestState
import QromOT.Efficiency.Honest.Output
import QromOT.Efficiency.Reduction.Codec.WarmFlight

/-! Packed phase and view structure of the native passive simulator. -/

noncomputable section
set_option backward.isDefEq.respectTransparency false
namespace QromOT.BatchOT.Global.PassiveQPTAdvance

open Cslib Cslib.Crypto.Protocols.UC.Quantum
open QromOT.BatchOT QromOT.BatchOTq Compact CertifiedNetworkCodecs CertifiedNetworkPorts CertifiedPartyUniform
open HonestQPTFrame CertifiedFixedCodec
open SimQPT (active passiveStage view digestCode checks both)

variable {P : Params}

private def PhaseFields (P : Params) : Fin 6 → Type :=
  ![Unit,Unit,Unit,P.Choice,P.Choice × P.Pairs,P.Choice × P.Pairs]

private def phaseCode (D : Fields P) : (i : Fin 6) → BitCode (PhaseFields P i) :=
  let pair := (choice P).prod (pairs P D)
  Fin.cases BitCode.unit (Fin.cases BitCode.unit (Fin.cases BitCode.unit
    (Fin.cases (choice P) (Fin.cases pair (Fin.cases pair (fun j => nomatch j))))))

def phaseTag : PassiveRuntime.Phase P → Fin 6
  | .keys => 0
  | .response => 1
  | .correction => 2
  | .payload _ => 3
  | .finish _ _ => 4
  | .done _ _ => 5

def phaseData (D : Fields P) : PassiveRuntime.Phase P → Word
  | .keys | .response | .correction => []
  | .payload u => word (choice P) u
  | .finish u Y | .done u Y => word (choice P) u ++ word (pairs P D) Y

theorem phaseWord (D : Fields P) (p : PassiveRuntime.Phase P) :
    word (passiveStage P D) p = tag (tagWord (phaseTag p)) (phaseData D p) (passiveStage P D).width := by
  have hg (i : Fin 6) (x : PhaseFields P i) :
      word (BitCode.tagged (phaseCode D)) ⟨i,x⟩ =
        tag (tagWord i) (word (phaseCode D i) x) (passiveStage P D).width := by
    rw [word_tagged_single]
    have hw : (passiveStage P D).width = 3 + BitCode.supWidth (Equiv.refl _) (phaseCode D) := rfl
    have ht : (tagWord i).length = 3 := rfl
    rw [hw]
    simp only [tag,ht,CertifiedPartyUniform.length_word,Nat.add_sub_cancel_left]
  cases p with
  | keys => exact hg 0 ()
  | response => exact hg 1 ()
  | correction => exact hg 2 ()
  | payload u => exact hg 3 u
  | finish u Y =>
    have h : word (phaseCode D 4) (u,Y) = word (choice P) u ++ word (pairs P D) Y :=
      CertifiedPartyUniform.word_prod _ _ _
    exact (hg 4 (u,Y)).trans (by rw [h]; rfl)
  | done u Y =>
    have h : word (phaseCode D 5) (u,Y) = word (choice P) u ++ word (pairs P D) Y :=
      CertifiedPartyUniform.word_prod _ _ _
    exact (hg 5 (u,Y)).trans (by rw [h]; rfl)

theorem activeWord (D : Fields P) (s : PassiveRuntime.Active P) :
    word (active P D) s = word (view P D) s.v ++ word (passiveStage P D) s.phase := by
  unfold active
  rw [word_transfer,CertifiedPartyUniform.word_prod]
  rfl

def phaseAt (D : Fields P) (s : Word) : Word := slice s (view P D).width 3
def activeView (D : Fields P) (s : Word) : Word := s.take (view P D).width
def choiceAt (D : Fields P) (s : Word) : Word := slice s ((view P D).width + 3) (choice P).width
def pairsAt (D : Fields P) (s : Word) : Word :=
  slice s ((view P D).width + 3 + (choice P).width) (pairs P D).width

def update (D : Fields P) (s : Word) (j : Fin 6) (body : Word) : Word :=
  activeView D s ++ tag (tagWord j) body (passiveStage P D).width

theorem activeView_exact (D : Fields P) (s : PassiveRuntime.Active P) :
    activeView D (word (active P D) s) = word (view P D) s.v := by
  rw [activeView,activeWord,← CertifiedPartyUniform.length_word (view P D) s.v,List.take_left]

theorem phaseAt_exact (D : Fields P) (s : PassiveRuntime.Active P) :
    phaseAt D (word (active P D) s) = tagWord (phaseTag s.phase) := by
  rw [phaseAt,activeWord,phaseWord,← CertifiedPartyUniform.length_word (view P D) s.v]
  have h : (tagWord (phaseTag s.phase)).length = 3 := rfl
  rw [← h]
  simp only [slice,List.drop_left,tag,List.append_assoc,List.take_left]

theorem update_exact (D : Fields P) (s : PassiveRuntime.Active P) (p : PassiveRuntime.Phase P) :
    update D (word (active P D) s) (phaseTag p) (phaseData D p) =
      word (active P D) {s with phase := p} := by
  rw [update,activeView_exact,← phaseWord,activeWord]

private theorem phasePayload (D : Fields P) (s : PassiveRuntime.Active P) :
    ∃ tail, word (active P D) s = (word (view P D) s.v ++ tagWord (phaseTag s.phase)) ++
      phaseData D s.phase ++ tail := by
  rw [activeWord,phaseWord]
  exact ⟨List.replicate ((passiveStage P D).width - (tagWord (phaseTag s.phase)).length -
    (phaseData D s.phase).length) false,by simp only [tag,List.append_assoc]⟩

theorem choiceAt_exact (D : Fields P) (s : PassiveRuntime.Active P) (u : P.Choice)
    (h : (∃ Y, s.phase = .finish u Y) ∨ (∃ Y, s.phase = .done u Y) ∨ s.phase = .payload u) :
    choiceAt D (word (active P D) s) = word (choice P) u := by
  obtain ⟨r,hr⟩ := phasePayload D s
  let pre := word (view P D) s.v ++ tagWord (phaseTag s.phase)
  have hp : pre.length = (view P D).width + 3 := by
    rw [List.length_append,CertifiedPartyUniform.length_word]
    rfl
  unfold choiceAt
  rw [← hp,hr]
  rcases h with ⟨Y,h⟩ | ⟨Y,h⟩ | h <;> simp only [h,phaseData]
  · simpa only [pre,h,CertifiedPartyUniform.length_word,List.append_assoc] using
      slice_append (word (view P D) s.v ++ tagWord (phaseTag (.finish u Y))) (word (choice P) u)
        (word (pairs P D) Y ++ r)
  · simpa only [pre,h,CertifiedPartyUniform.length_word,List.append_assoc] using
      slice_append (word (view P D) s.v ++ tagWord (phaseTag (.done u Y))) (word (choice P) u)
        (word (pairs P D) Y ++ r)
  · simpa only [pre,h,CertifiedPartyUniform.length_word] using
      slice_append (word (view P D) s.v ++ tagWord (phaseTag (.payload u))) (word (choice P) u) r

theorem pairsAt_exact (D : Fields P) (s : PassiveRuntime.Active P) (u : P.Choice) (Y : P.Pairs)
    (h : s.phase = .finish u Y ∨ s.phase = .done u Y) :
    pairsAt D (word (active P D) s) = word (pairs P D) Y := by
  obtain ⟨r,hr⟩ := phasePayload D s
  let pre := word (view P D) s.v ++ tagWord (phaseTag s.phase) ++ word (choice P) u
  have hp : pre.length = (view P D).width + 3 + (choice P).width := by
    simp only [pre,List.length_append,CertifiedPartyUniform.length_word]
    rfl
  unfold pairsAt
  rw [← hp,hr]
  rcases h with h | h <;> simp only [h,phaseData]
  · simpa only [pre,h,CertifiedPartyUniform.length_word,List.append_assoc] using
      slice_append (word (view P D) s.v ++ tagWord (phaseTag (.finish u Y)) ++ word (choice P) u)
        (word (pairs P D) Y) r
  · simpa only [pre,h,CertifiedPartyUniform.length_word,List.append_assoc] using
      slice_append (word (view P D) s.v ++ tagWord (phaseTag (.done u Y)) ++ word (choice P) u)
        (word (pairs P D) Y) r

end QromOT.BatchOT.Global.PassiveQPTAdvance
