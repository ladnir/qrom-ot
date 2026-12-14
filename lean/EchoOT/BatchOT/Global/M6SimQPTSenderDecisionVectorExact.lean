import EchoOT.BatchOT.Global.M6SimQPTSenderDecisionSearch
import EchoOT.BatchOT.Global.M6SimQPTSenderDecisionRowVector

namespace EchoOT.BatchOT.Global.M6SimQPTExplicit
open Cslib Cslib.Crypto.Protocols.UC.Quantum
open EchoOT.BatchOT EchoOT.BatchOTq CorruptSender
open M6NetworkCodecs M6NetworkPorts M6HonestQPTState M6HonestQPTField M6HonestQPTTags
open M6HonestQPTFrame (FieldWidths)
open Turing.MultiTapeTM ComputableInPolyTime

variable {F : ℕ → Params} {D : ∀ k, Fields (F k)} {T : ∀ k, TapeFields (F k)}

theorem decisionRowVector_exact (A : Algebra F D) (B : Crypto F D T) (k : ℕ)
    (keys : (F k).Row × ZMod 2 → (F k).KeyCoins) (b : (F k).Row → ZMod 2)
    (p : (F k).Packet) (V : View (F k)) :
    decisionRowVector A B k (word (M6SimQPT.keyTape (F k) (T k)) keys)
      (word (rows (F k) zmod2Code) b) (word (packetCode (F k)) p)
      (mainWord (F k) .setupShared V.shared) (mainWord (F k) .tweakExp V.tweakVal) =
    (List.finRange (Fintype.card (F k).Row)).map (fun i =>
      let j := (F k).rowEnum.symm i
      (word (F k).labCode (labelsAt V (Function.curry keys) p b j),
        word (F k).labCode (diff V (Function.curry keys) p j))) := by
  rw [decisionRowVector,List.map_range_eq_ofFn,List.finRange,List.map_ofFn]
  congr 1
  funext i
  simpa only [Equiv.apply_symm_apply,Function.comp_apply] using
    decisionRow_exact A B k ((F k).rowEnum.symm i) keys b p V

def checkColumns (A : Algebra F D) (B : Crypto F D T) (I : CheckIndex F D) (k : ℕ)
    (exp labels : Word) : List (Word × Word) :=
  (List.range (Fintype.card (F k).Check)).map (fun j =>
    (decisionColumn B I k j exp,columnAgg A B I k j exp labels))

theorem checkColumns_exact (A : Algebra F D) (B : Crypto F D T) (I : CheckIndex F D) (k : ℕ)
    (exp : (F k).CheckVal) (labels : (F k).Row → (F k).L) :
    checkColumns A B I k (mainWord (F k) .checkExp exp) (word (rows (F k) (F k).labCode) labels) =
      (List.finRange (Fintype.card (F k).Check)).map (fun j =>
        (List.ofFn (fun i => decide ((F k).column exp ((D k).checks.symm j) ((F k).rowEnum.symm i) = 1)),
         word (F k).labCode (mix ((F k).column exp ((D k).checks.symm j)) labels))) := by
  rw [checkColumns,List.map_range_eq_ofFn,List.finRange,List.map_ofFn]
  congr 1
  funext j
  have c := decisionColumn_exact B I k ((D k).checks.symm j) exp
  have t := columnAgg_exact A B I k ((D k).checks.symm j) exp labels
  simp only [Equiv.apply_symm_apply] at c t
  exact Prod.ext c t

theorem checkColumns_lift (A : Algebra F D) (B : Crypto F D T) (I : CheckIndex F D)
    (w : FieldWidths F D T)
    {X : Type} {input : X ↪ Word} {k : X → ℕ} {exp labels : X → Word}
    (hk : ComputableInPolyTime k input encUnary) (he : ComputableInPolyTime exp input encBits)
    (hl : ComputableInPolyTime labels input encBits) :
    ComputableInPolyTime (fun x => checkColumns A B I (k x) (exp x) (labels x)) input
      (encList (encProd encBits encBits)) := by
  let p := fst input encUnary
  let j := snd input encUnary
  exact mapWithInput (ComputableInPolyTime.range.comp (w.checks.comp hk))
    ((decisionColumn_lift B I w (hk.comp p) j (he.comp p)).prod
      (columnAgg_lift A B I w (hk.comp p) j (he.comp p) (hl.comp p)))

end EchoOT.BatchOT.Global.M6SimQPTExplicit
