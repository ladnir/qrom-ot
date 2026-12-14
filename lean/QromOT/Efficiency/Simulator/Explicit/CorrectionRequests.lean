import QromOT.Efficiency.Simulator.Explicit.CorrectionPayload
import QromOT.Efficiency.Simulator.Explicit.ReceiverInput

/-! # Packed ideal requests and selected output rows for receiver correction -/

noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 850000
namespace QromOT.BatchOT.Global.SimQPTExplicit

open Cslib Cslib.Quantum Cslib.Probability Cslib.Crypto.Protocols.UC Cslib.Crypto.Protocols.UC.Quantum
open QromOT.BatchOT QromOT.BatchOTq Compact Receiver.Sim CertifiedNetworkCodecs CertifiedNetworkPorts CertifiedPartyUniform
open HonestQPTFrame (tag tag_ppt FieldWidths)
open HonestQPTPayload (outAgg outAgg_exact outAgg_lift choiceBit choiceBit_exact choiceBit_lift)
open HonestQPTState (TapeFields rows)
open HonestQPTField
open SimQPT (chosenWord chosenWord_exact chosenWord_ppt packed_vector)
open Turing.MultiTapeTM ComputableInPolyTime

variable {P : Params}

def selectRequest (D : Fields P) (choice : List Bool) : List Bool :=
  false :: true :: tag [true,false] choice (batchInput P D).width

def pollRequest (D : Fields P) : List Bool :=
  false :: true :: tag [false,true] [] (batchInput P D).width

private theorem batch_request_shape (D : Fields P) (x : BatchInput P) :
    word (partyRequest P D) (1,x) = true :: word (batchInput P D) x := by
  rw [partyRequest,word_prod,show word partyIndex 1 = [true] by decide]
  rfl

theorem selectRequest_exact (D : Fields P) (u : P.Choice) :
    selectRequest D (word (choice P) u) = false :: word (partyRequest P D) (1,.choose u) := by
  rw [selectRequest,batch_request_shape]
  let Y : Fin 3 → Type := ![P.Pairs,P.Choice,Unit]
  let C : (j : Fin 3) → BitCode (Y j) :=
    Fin.cases (pairs P D) (Fin.cases (choice P) (Fin.cases BitCode.unit (fun j => nomatch j)))
  change _ = false :: true :: word (BitCode.tagged C) ⟨(1 : Fin 3),u⟩
  rw [word_tagged_single,show tagWord (1 : Fin 3) = [true,false] by decide]
  have hw : (batchInput P D).width = 2 + BitCode.supWidth (Equiv.refl _) C := rfl
  rw [hw]
  simp only [tag,List.length_cons,List.length_nil,Nat.zero_add,Nat.add_sub_cancel_left,length_word]
  rfl

theorem pollRequest_exact (D : Fields P) :
    pollRequest D = false :: word (partyRequest P D) (1,.query) := by
  rw [pollRequest,batch_request_shape]
  let Y : Fin 3 → Type := ![P.Pairs,P.Choice,Unit]
  let C : (j : Fin 3) → BitCode (Y j) :=
    Fin.cases (pairs P D) (Fin.cases (choice P) (Fin.cases BitCode.unit (fun j => nomatch j)))
  change _ = false :: true :: word (BitCode.tagged C) ⟨(2 : Fin 3),()⟩
  rw [word_tagged_single,show tagWord (2 : Fin 3) = [false,true] by decide]
  have hw : (batchInput P D).width = 2 + BitCode.supWidth (Equiv.refl _) C := rfl
  rw [hw]
  simp only [tag,List.length_cons,List.length_nil,Nat.zero_add,Nat.add_sub_cancel_left,Nat.sub_zero]
  rfl

theorem delivered_output_word (D : Fields P) (v : P.Output) :
    word (partyReply P D) (some (.delivered v)) = true :: true :: word (output P D) v := by
  unfold partyReply
  rw [CertifiedFixedCodec.senderOptionSome]
  change true :: word (option (output P D)) (some v) = _
  rw [CertifiedFixedCodec.senderOptionSome]

def outputReady (w : List Bool) : Bool :=
  decide (w.take 2 = [true,true])

theorem outputReady_exact (D : Fields P) (v : Option (OTOutput P.Output)) :
    outputReady (word (partyReply P D) v) =
      match v with | some (.delivered _) => true | _ => false := by
  cases v with
  | none =>
    have h (n : ℕ) : List.replicate n false ≠ [true,true] := by cases n <;> simp [List.replicate_succ]
    simp only [outputReady,partyReply,option_none_word,List.take_replicate,decide_eq_false_iff_not]
    exact h _
  | some v =>
    cases v with
    | delivered v => rw [delivered_output_word]; rfl
    | aborted =>
      unfold partyReply
      rw [CertifiedFixedCodec.senderOptionSome]
      change outputReady (true :: word (option (output P D)) none) = false
      simp [outputReady,option_none_word,List.replicate_succ]

theorem outputReady_ppt : ComputableInPolyTime outputReady encBits encBool :=
  decide_eq' (bitsTakeWithInput (id' (encIn := encBits)) (const 2)) (const [true,true])

variable {F : ℕ → Params} {D : ∀ k, Fields (F k)} {T : ∀ k, TapeFields (F k)}
  (A : Algebra F D) (B : Crypto F D T)

def selectedChoice (k : ℕ) (seed labels correction : List Bool) : List Bool :=
  ((List.range (F k).n).map fun j => chosenWord A k (outAgg A B k j seed labels) (choiceBit correction j)).flatten

theorem selectedChoice_exact (k : ℕ) (r : (F k).Row → (F k).L) (f : (F k).Flight5) :
    selectedChoice A B k (word (D k).outSeed f.1) (word (rows (F k) (F k).labCode) r)
      (word (choice (F k)) f.2) = word (choice (F k)) (chosen r f) := by
  unfold selectedChoice
  rw [HonestQPTSender.range_map]
  change _ = word (zmod2Code.pi (F k).n) (chosen r f)
  rw [packed_vector zmod2Code (chosen r f)]
  congr 1
  apply List.map_congr_left
  intro j _
  rw [outAgg_exact,choiceBit_exact]
  exact chosenWord_exact A k r f j

variable {X : Type} {i : X ↪ List Bool} {k : X → ℕ} {seed labels correction : X → List Bool}

theorem selectedChoice_ppt (w : FieldWidths F D T) (hk : ComputableInPolyTime k i encUnary)
    (hs : ComputableInPolyTime seed i encBits) (hl : ComputableInPolyTime labels i encBits)
    (hc : ComputableInPolyTime correction i encBits) :
    ComputableInPolyTime (fun x => selectedChoice A B (k x) (seed x) (labels x) (correction x)) i encBits := by
  let p := fst i encUnary
  let j := snd i encUnary
  exact bitsFlatten (mapWithInput (ComputableInPolyTime.range.comp (w.n.comp hk))
    (f := fun x j => chosenWord A (k x) (outAgg A B (k x) j (seed x) (labels x)) (choiceBit (correction x) j))
    (chosenWord_ppt A (hk.comp p) (outAgg_lift A B w (hk.comp p) j (hs.comp p) (hl.comp p))
      (choiceBit_lift (hc.comp p) j)))

theorem selectRequest_ppt (wn : Count F) (wm : MessageWidth F D)
    (hk : ComputableInPolyTime k i encUnary) (hc : ComputableInPolyTime correction i encBits) :
    ComputableInPolyTime (fun x => selectRequest (D (k x)) (correction x)) i encBits :=
  bitsCons (const false) (bitsCons (const true) (tag_ppt (const [true,false]) hc ((width_batchInput F D wn wm).comp hk)))

theorem pollRequest_ppt (wn : Count F) (wm : MessageWidth F D) (hk : ComputableInPolyTime k i encUnary) :
    ComputableInPolyTime (fun x => pollRequest (D (k x))) i encBits :=
  bitsCons (const false)
    (bitsCons (const true) (tag_ppt (const [false,true]) (const []) ((width_batchInput F D wn wm).comp hk)))

end QromOT.BatchOT.Global.SimQPTExplicit
