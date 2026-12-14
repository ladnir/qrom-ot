import EchoOT.BatchOT.Global.M6SimQPTSenderDecisionLabels

namespace EchoOT.BatchOT.Global.M6SimQPTExplicit
open Cslib Cslib.Crypto.Protocols.UC.Quantum
open EchoOT.BatchOT EchoOT.BatchOTq CorruptSender
open M6NetworkCodecs M6NetworkPorts M6HonestQPTState M6HonestQPTField M6HonestQPTTags
open M6HonestQPTFrame (FieldWidths tapeRow tapeRow_exact tapeRow_lift)
open Turing.MultiTapeTM ComputableInPolyTime

variable {F : ℕ → Params} {D : ∀ k, Fields (F k)} {T : ∀ k, TapeFields (F k)}

/-- Retain both the selected label and the difference after two decryptions. -/
def decisionRow (A : Algebra F D) (B : Crypto F D T) (k j : ℕ)
    (keys bits packet shared tweak : Word) : Word × Word :=
  let x := decisionLabel A B k j keys [false] packet shared tweak
  let y := decisionLabel A B k j keys [true] packet shared tweak
  (if branch (tapeRow zmod2Code bits j) then y else x,A.labAdd.run (k,y,x))

def decisionRowVector (A : Algebra F D) (B : Crypto F D T) (k : ℕ)
    (keys bits packet shared tweak : Word) : List (Word × Word) :=
  (List.range (Fintype.card (F k).Row)).map (fun j => decisionRow A B k j keys bits packet shared tweak)

theorem decisionRow_exact (A : Algebra F D) (B : Crypto F D T) (k : ℕ) (j : (F k).Row)
    (keys : (F k).Row × ZMod 2 → (F k).KeyCoins) (b : (F k).Row → ZMod 2)
    (p : (F k).Packet) (V : View (F k)) :
    decisionRow A B k ((F k).rowEnum j).val (word (M6SimQPT.keyTape (F k) (T k)) keys)
      (word (rows (F k) zmod2Code) b) (word (packetCode (F k)) p)
      (mainWord (F k) .setupShared V.shared) (mainWord (F k) .tweakExp V.tweakVal) =
    (word (F k).labCode (labelsAt V (Function.curry keys) p b j),
      word (F k).labCode (diff V (Function.curry keys) p j)) := by
  refine Prod.ext ?_ (decisionDiff_exact A B k j keys p V)
  simp only [decisionRow,tapeRow_exact,branch_word,decide_eq_true_eq,labelsAt]
  have h : ∀ a : ZMod 2, a = 0 ∨ a = 1 := by decide
  rcases h (b j) with hz|ho
  · simp only [hz,show (0 : ZMod 2) ≠ 1 by decide,ite_false]
    exact decisionLabel_exact A B k j 0 keys p V
  · simp only [ho,ite_true]
    exact decisionLabel_exact A B k j 1 keys p V

theorem decisionRow_lift (A : Algebra F D) (B : Crypto F D T) (w : FieldWidths F D T)
    {X : Type} {input : X ↪ Word} {k j : X → ℕ} {keys bits packet shared tweak : X → Word}
    (hk : ComputableInPolyTime k input encUnary) (hj : ComputableInPolyTime j input encUnary)
    (hkeys : ComputableInPolyTime keys input encBits) (hb : ComputableInPolyTime bits input encBits)
    (hp : ComputableInPolyTime packet input encBits) (hs : ComputableInPolyTime shared input encBits)
    (ht : ComputableInPolyTime tweak input encBits) :
    ComputableInPolyTime (fun x => decisionRow A B (k x) (j x) (keys x) (bits x) (packet x) (shared x) (tweak x))
      input (encProd encBits encBits) := by
  have x0 := decisionLabel_lift A B w hk hj hkeys (const [false]) hp hs ht
  have x1 := decisionLabel_lift A B w hk hj hkeys (const [true]) hp hs ht
  have bb := branch_lift (tapeRow_lift (c := fun _ => zmod2Code) (const 1) hk hj hb)
  exact (bb.ite x1 x0).prod (A.labAdd.lift hk x1 x0)

theorem decisionRowVector_lift (A : Algebra F D) (B : Crypto F D T) (w : FieldWidths F D T)
    {X : Type} {input : X ↪ Word} {k : X → ℕ} {keys bits packet shared tweak : X → Word}
    (hk : ComputableInPolyTime k input encUnary) (hkeys : ComputableInPolyTime keys input encBits)
    (hb : ComputableInPolyTime bits input encBits)
    (hp : ComputableInPolyTime packet input encBits) (hs : ComputableInPolyTime shared input encBits)
    (ht : ComputableInPolyTime tweak input encBits) :
    ComputableInPolyTime (fun x => decisionRowVector A B (k x) (keys x) (bits x) (packet x) (shared x) (tweak x))
      input (encList (encProd encBits encBits)) := by
  let p := fst input encUnary
  exact mapWithInput (ComputableInPolyTime.range.comp (w.rows.comp hk))
    (decisionRow_lift A B w (hk.comp p) (snd input encUnary)
      (hkeys.comp p) (hb.comp p) (hp.comp p) (hs.comp p) (ht.comp p))

end EchoOT.BatchOT.Global.M6SimQPTExplicit
