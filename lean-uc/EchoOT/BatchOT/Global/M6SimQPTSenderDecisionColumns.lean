import EchoOT.BatchOT.Global.M6SimQPTSenderDecisionRowVector
import EchoOT.BatchOT.Global.M6HonestQPTPayloadRecvPPT

/-! All encoded columns and output labels from the selected branch labels. -/
namespace EchoOT.BatchOT.Global.M6SimQPTExplicit
open Cslib Cslib.Crypto.Protocols.UC.Quantum
open EchoOT.BatchOT EchoOT.BatchOTq Compact CorruptSender
open M6NetworkCodecs M6NetworkPorts M6HonestQPTState M6HonestQPTField M6HonestQPTTags
open M6HonestQPTAddrWord M6HonestQPTPayload
open M6HonestQPTFrame (FieldWidths)
open M6HonestQPTFirst (rowWord rowWord_lift)
open Turing.MultiTapeTM ComputableInPolyTime

variable {F : ℕ → Params} {D : ∀ k, Fields (F k)} {T : ∀ k, TapeFields (F k)}

def decisionColumn (B : Crypto F D T) (I : CheckIndex F D) (k j : ℕ) (exp : Word) : Word :=
  (List.range (Fintype.card (F k).Row)).map
    (fun i => branch (B.column.run (k,exp,I.run k j,rowWord (F k) i)))

theorem decisionColumn_exact (B : Crypto F D T) (I : CheckIndex F D) (k : ℕ) (j : (F k).Check)
    (exp : (F k).CheckVal) :
    decisionColumn B I k ((D k).checks j).val (mainWord (F k) .checkExp exp) =
    List.ofFn (fun i => decide ((F k).column exp j ((F k).rowEnum.symm i) = 1)) := by
  rw [decisionColumn,List.map_range_eq_ofFn]
  congr 1
  funext i
  have h := rowIndex_exact (F k) ((F k).rowEnum.symm i)
  simp only [Equiv.apply_symm_apply] at h
  rw [I.exact,rowWord,h,B.column_exact,branch_word]

theorem decisionColumn_lift (B : Crypto F D T) (I : CheckIndex F D) (w : FieldWidths F D T)
    {X : Type} {input : X ↪ Word} {k j : X → ℕ} {exp : X → Word}
    (hk : ComputableInPolyTime k input encUnary) (hj : ComputableInPolyTime j input encUnary)
    (he : ComputableInPolyTime exp input encBits) :
    ComputableInPolyTime (fun x => decisionColumn B I (k x) (j x) (exp x)) input encBits := by
  let p := fst input encUnary
  let ix := rowWord_lift w (hk.comp p) (snd input encUnary)
  have c := (I.ppt.comp (hk.prod hj)).comp p
  have b := branch_lift (B.column.ppt.comp ((hk.comp p).prod ((he.comp p).prod (c.prod ix))))
  refine (bitsFlatten (mapWithInput (ComputableInPolyTime.range.comp (w.rows.comp hk))
    (f := fun x i => [branch (B.column.run (k x,exp x,I.run (k x) (j x),rowWord (F (k x)) i))])
    (bitsCons b (const [])))).of_enc_eq ?_
  intro x
  simp only [decisionColumn,Function.comp_apply]
  congr 1
  induction (List.range (Fintype.card (F (k x)).Row)) with
  | nil => rfl
  | cons j js ih =>
    simp only [List.map_cons,List.flatten_cons,List.singleton_append]
    exact congrArg (List.cons _) ih

def decisionOut (A : Algebra F D) (B : Crypto F D T) (k : ℕ) (seed labs : Word) : Word :=
  ((List.range (F k).n).map (fun j => outAgg A B k j seed labs)).flatten

theorem decisionOut_exact (A : Algebra F D) (B : Crypto F D T) (k : ℕ) (seed : (F k).OutSeed)
    (labs : (F k).Row → (F k).L) :
    decisionOut A B k (word (D k).outSeed seed) (word (rows (F k) (F k).labCode) labs) =
      word ((F k).labCode.pi (F k).n) (fun j => mix ((F k).outRow seed j) labs) := by
  rw [decisionOut,List.map_range_eq_ofFn,M6SimQPT.packed_vector]
  simp only [List.finRange,List.map_ofFn]
  congr 2
  funext j
  exact outAgg_exact A B k j seed labs

theorem decisionOut_lift (A : Algebra F D) (B : Crypto F D T) (w : FieldWidths F D T)
    {X : Type} {input : X ↪ Word} {k : X → ℕ} {seed labs : X → Word}
    (hk : ComputableInPolyTime k input encUnary)
    (hs : ComputableInPolyTime seed input encBits) (hl : ComputableInPolyTime labs input encBits) :
    ComputableInPolyTime (fun x => decisionOut A B (k x) (seed x) (labs x)) input encBits := by
  let p := fst input encUnary
  exact bitsFlatten (mapWithInput (ComputableInPolyTime.range.comp (w.n.comp hk))
    (outAgg_lift A B w (hk.comp p) (snd input encUnary) (hs.comp p) (hl.comp p)))

end EchoOT.BatchOT.Global.M6SimQPTExplicit
