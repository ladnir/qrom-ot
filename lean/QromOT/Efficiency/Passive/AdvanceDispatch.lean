import QromOT.Efficiency.Passive.AdvanceMemory
import QromOT.Efficiency.Simulator.Explicit.OtherActivation

/-! Unified dispatch for fresh and active passive simulator states. -/

noncomputable section
set_option backward.isDefEq.respectTransparency false
namespace QromOT.BatchOT.Global.PassiveQPTAdvance

open Cslib Cslib.Quantum Cslib.Probability Cslib.Crypto.Protocols.UC Cslib.Crypto.Protocols.UC.Quantum
open QromOT.BatchOT QromOT.BatchOTq Compact Receiver.Rows CertifiedNetworkCodecs CertifiedNetworkPorts CertifiedPartyUniform
open HonestQPTFrame
open HonestQPTState (TapeFields)
open SimQPT (active passiveStage view fresh honestMemory WidthFields word_passiveFresh imported importedLend)
open SimQPTExplicit (Defaults passiveView passiveSchedule)
open CertifiedFixedCodec.PassiveSchedule (isRead isDeliver party)
open HonestQPTField (branch_lift)
open Turing.MultiTapeTM ComputableInPolyTime
open ReceiverRuntime (Schedule)

variable {F : ℕ → Params} {D : ∀ k, Fields (F k)} {T : ∀ k, TapeFields (F k)}
  {hide : ∀ k, RowHiding (F k)} {tail : ∀ k, BitCode (hide k).Tail}
  {Sid : Type} [Session Sid] (sid : Sid)
  {AQ AR : ℕ → Type} {LA : (k : ℕ) → ℕ → AQ k → Type}
  (external : Computational.Presentation (fun k => LA k k) (fun k => netSpec (AQ k) (AR k)))

abbrev FreshView := ℕ → ℕ → Word → FunctionOracleComp (DeviceOperation ⊕ (imported D sid external).Channel) Word

abbrev FreshPPT (draw : FreshView (D := D) sid external) :=
  IsOraclePPTOn (encProd encUnary (encProd encUnary encBits)) encBits
    (fun x : ℕ × (ℕ × List Bool) => draw x.1 x.2.1 x.2.2)

abbrev FreshExact (draw : FreshView (D := D) sid external) (d : ∀ k, Defaults (F k)) :=
  ∀ (k cap : ℕ) (pos : WirePos (ReceiverRuntime.W (F k) Sid)),
    (∀ j : ReceiverRuntime.Reg (F k) Sid, pos (.inl j) = j.val) →
    ∀ c : PassiveCoins (hide k),
      draw k cap (word (fresh (F k) (T k) (D k) (tail k)) c) =
        word (view (F k) (D k)) <$> lowerAt D sid external k pos cap
          (ProbOracleComp.simulate PassiveRuntime.viewAction (passiveView (d k) (hide k) c))

def captureFresh (T : TapeFields P) (D : Fields P) {H : RowHiding P} (tail : BitCode H.Tail) (s : Word) : Word :=
  slice s 1 (fresh P T D tail).width

theorem captureFresh_exact (T : TapeFields P) (D : Fields P) {H : RowHiding P} (tail : BitCode H.Tail)
    (c : PassiveCoins H) :
    captureFresh T D tail (word (honestMemory P T D tail) (.fresh c)) = word (fresh P T D tail) c := by
  rw [word_passiveFresh]
  have h := slice_append (tagWord (0 : Fin 2)) (word (fresh P T D tail) c)
    (List.replicate (SimQPT.passivePadding T D tail) false)
  have ht : (tagWord (0 : Fin 2)).length = 1 := rfl
  simpa only [captureFresh,ht,CertifiedPartyUniform.length_word] using h

def wordMemory (draw : FreshView (D := D) sid external) (k cap : ℕ)
    (read deliver sender : Bool) (s : Word) :
    FunctionOracleComp (DeviceOperation ⊕ (imported D sid external).Channel) (Word × Word) :=
  let run := wordAdvance D sid external k cap read deliver sender
  let work := if s.headD false then run (captureActive (D k) s) else do
    let v ← draw k cap (captureFresh (T k) (D k) (tail k) s)
    run (activeStart (D k) v)
  (fun r => (true :: r.1,wrapActive (T k) (D k) (tail k) r.2)) <$> work

set_option maxHeartbeats 1800000 in
theorem wordMemory_exact (draw : FreshView (D := D) sid external) (d : ∀ k, Defaults (F k))
    (hd : FreshExact (D := D) (T := T) (tail := tail) sid external draw d)
    (k cap : ℕ) (pos : WirePos (ReceiverRuntime.W (F k) Sid))
    (hp : ∀ j : ReceiverRuntime.Reg (F k) Sid, pos (.inl j) = j.val)
    (q : Schedule (F k)) (s : PassiveRuntime.Memory (hide k)) :
    wordMemory (T := T) (tail := tail) sid external draw k cap (isRead q) (isDeliver q) (decide (party q = 0))
        (word (honestMemory (F k) (T k) (D k) (tail k)) s) =
      (fun r => (true :: word (realReply (F k) (D k)) r.1,
        word (honestMemory (F k) (T k) (D k) (tail k)) r.2)) <$>
        lowerAt D sid external k pos cap (passiveSchedule (d k) (hide k) q s) := by
  cases s with
  | active s =>
    have h : (word (honestMemory (F k) (T k) (D k) (tail k)) (.active s)).headD false = true := by
      rw [← wrapActive_exact]
      rfl
    simp only [wordMemory,h,ite_true,captureActive_exact]
    rw [wordAdvance_exact D sid external k cap pos q s]
    unfold passiveSchedule
    simp only [pure_bind,bind_pure_comp,lowerAt_map,Functor.map_map]
    congr 1
    funext r
    simp only [encodeResult,wrapActive_exact]
  | fresh c =>
    have h : (word (honestMemory (F k) (T k) (D k) (tail k)) (.fresh c)).headD false = false := by
      rw [word_passiveFresh]
      rfl
    simp only [wordMemory,h,Bool.false_eq_true,ite_false,captureFresh_exact,hd k cap pos hp c,
      bind_map_left,activeStart_exact,map_bind]
    unfold passiveSchedule
    simp only [bind_pure_comp,lowerAt_bind,lowerAt_map,map_bind,Functor.map_map,pure_bind]
    apply bind_congr
    intro vf
    rw [wordAdvance_exact D sid external k cap pos q {v := vf},Functor.map_map]
    congr 1
    funext r
    simp only [encodeResult,wrapActive_exact]

end QromOT.BatchOT.Global.PassiveQPTAdvance
