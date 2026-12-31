import Batteries.Tactic.OpenPrivate
import QromOT.Efficiency.Passive.AdvancePPT
import QromOT.Efficiency.Simulator.InitPassive

/-! Fresh/active private state framing for passive simulator dispatch. -/

noncomputable section
set_option backward.isDefEq.respectTransparency false
namespace QromOT.BatchOT.Global.PassiveQPTAdvance

open Cslib Cslib.Crypto.Protocols.UC.Quantum
open QromOT.BatchOT QromOT.BatchOTq Compact Receiver.Rows CertifiedNetworkCodecs CertifiedNetworkPorts CertifiedPartyUniform
open HonestQPTFrame
open HonestQPTState (TapeFields)
open SimQPT (active passiveStage view fresh honestMemory WidthFields width_passiveFresh)
open Turing.MultiTapeTM ComputableInPolyTime
open private honestField from QromOT.Efficiency.Simulator.HonestState

variable {P : Params} {H : RowHiding P}

def activePadding (T : TapeFields P) (D : Fields P) (tail : BitCode H.Tail) : ℕ :=
  max (fresh P T D tail).width (active P D).width - (active P D).width

def wrapActive (T : TapeFields P) (D : Fields P) (tail : BitCode H.Tail) (s : Word) : Word :=
  [true] ++ s ++ List.replicate (activePadding T D tail) false

theorem wrapActive_exact (T : TapeFields P) (D : Fields P) (tail : BitCode H.Tail) (s : PassiveRuntime.Active P) :
    wrapActive T D tail (word (active P D) s) = word (honestMemory P T D tail) (.active s) := by
  symm
  change List.ofFn (Fin.append (BitCode.natBits (BitCode.tagWidth 2) 1)
    (BitCode.padBits _ ((active P D).enc s))) = _
  rw [List.ofFn_fin_append, CertifiedPartyUniform.ofFn_padBits]
  · simp only [wrapActive,List.append_assoc, word, Function.Embedding.coeFn_mk]
    congr 3
    simp [activePadding, BitCode.supWidth, Fin.univ_succ]
    rfl
  · exact BitCode.le_supWidth (Equiv.refl (Fin 2))
      (Fin.cases (motive := fun i => BitCode (honestField P H i)) (fresh P T D tail)
        (Fin.cases (active P D) (fun j => nomatch j))) 1

def captureActive (D : Fields P) (s : Word) : Word := slice s 1 (active P D).width

theorem captureActive_exact (T : TapeFields P) (D : Fields P) (tail : BitCode H.Tail)
    (s : PassiveRuntime.Active P) :
    captureActive D (word (honestMemory P T D tail) (.active s)) = word (active P D) s := by
  rw [← wrapActive_exact]
  have h := slice_append [true] (word (active P D) s) (List.replicate (activePadding T D tail) false)
  simpa only [captureActive,wrapActive,CertifiedPartyUniform.length_word,List.length_cons,List.length_nil,Nat.zero_add] using h

def activeStart (D : Fields P) (v : Word) : Word :=
  v ++ tag (tagWord (0 : Fin 6)) [] (passiveStage P D).width

theorem activeStart_exact (D : Fields P) (v : PassiveView P) :
    activeStart D (word (view P D) v) =
      word (active P D) {v := v} := by
  rw [activeWord,phaseWord]
  rfl

variable {F : ℕ → Params} {D : ∀ k, Fields (F k)} {T : ∀ k, TapeFields (F k)}
  {hide : ∀ k, RowHiding (F k)} {tail : ∀ k, BitCode (hide k).Tail}
  {X : Type} {enc : X ↪ Word} {k : X → ℕ} {s : X → Word}

theorem wrapActive_lift (w : FieldWidths F D T) (W : WidthFields F T D hide tail)
    (hk : ComputableInPolyTime k enc encUnary) (hs : ComputableInPolyTime s enc encBits) :
    ComputableInPolyTime (fun x => wrapActive (T (k x)) (D (k x)) (tail (k x)) (s x)) enc encBits := by
  let cold := (width_passiveFresh W).comp hk
  let hot := (activeWidth w).comp hk
  let pad := (bitsReplicate false).comp (unary_sub' (unary_max.comp (cold.prod hot)) hot)
  exact bitsAppend (bitsAppend (ComputableInPolyTime.const [true]) hs) pad

theorem captureActive_lift (w : FieldWidths F D T) (hk : ComputableInPolyTime k enc encUnary)
    (hs : ComputableInPolyTime s enc encBits) :
    ComputableInPolyTime (fun x => captureActive (D (k x)) (s x)) enc encBits :=
  slice_lift hs (ComputableInPolyTime.const 1) ((activeWidth w).comp hk)

theorem activeStart_lift (w : FieldWidths F D T) (hk : ComputableInPolyTime k enc encUnary)
    (hs : ComputableInPolyTime s enc encBits) :
    ComputableInPolyTime (fun x => activeStart (D (k x)) (s x)) enc encBits :=
  bitsAppend hs (tag_ppt (ComputableInPolyTime.const (tagWord (0 : Fin 6)))
    (ComputableInPolyTime.const []) ((stageWidth w).comp hk))

end QromOT.BatchOT.Global.PassiveQPTAdvance
