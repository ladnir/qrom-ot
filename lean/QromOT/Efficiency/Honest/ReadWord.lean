import QromOT.Efficiency.Honest.WordActivation
import QromOT.Efficiency.Simulator.Read
import CslibFrontier.Foundations.Data.List.Lookup

/-! Executable basis reads at the actual emitted component origin. -/

noncomputable section
set_option backward.isDefEq.respectTransparency false
namespace QromOT.BatchOT.Global.HonestQPTReadWord

open Cslib Cslib.Quantum Cslib.Probability Cslib.Crypto.Protocols.UC Cslib.Crypto.Protocols.UC.Quantum
open QromOT.BatchOTq SessionRouting GlobalLayout BasisGates CertifiedSimLower HonestQPTRead HonestQPTAtomic
open Turing.MultiTapeTM ComputableInPolyTime DepWordInterface

variable {Sid : Type} [Session Sid]

def evalRequest (sid : Sid) (i : Fin 2) : List Bool :=
  delimit (CertifiedSetupWords.originEnc Sid (.component ⟨sid,some i⟩))

/-- Clock and storage are charged over the complete initialized register
word, with no port-dependent repositioning of the scratch wires. -/
def packedRead (sid : Sid) (i : Fin 2) (addressWidth answerWidth nativeWidth : ℕ) (address : List Bool) :
    FunctionOracleComp (DeviceOperation ⊕ Bool) (List Bool) :=
  let wires := List.range (addressWidth+answerWidth)
  SimQPT.answerPrefix nativeWidth <$> readPort false
    (encProd encBits (encList encUnary) (evalRequest sid i,wires))
    wires addressWidth (address ++ List.replicate answerWidth false)

theorem packedRead_lift {α : Type} {input : α ↪ List Bool} (sid : Sid) (i : Fin 2)
    {aw bw vw : α → ℕ} {address : α → List Bool}
    (ha : ComputableInPolyTime aw input encUnary) (hb : ComputableInPolyTime bw input encUnary)
    (hv : ComputableInPolyTime vw input encUnary) (hx : ComputableInPolyTime address input encBits) :
    IsOraclePPTOn input encBits (fun x => packedRead sid i (aw x) (bw x) (vw x) (address x)) := by
  have hw := ComputableInPolyTime.range.comp (unary_add' ha hb)
  exact SimQPT.simulator_read_ppt false ((ComputableInPolyTime.const (evalRequest sid i)).prod hw |>.encoding_comp)
    hw ha (bitsAppend hx ((bitsReplicate false).comp hb)) hv

theorem packedRead_exact {P : Params} (sid : Sid) (i : Fin 2) (h : HashPort)
    (x : Word (h.inputBits P)) (limit : ℕ) :
    let p : WirePos (ReceiverReal.Reg P Sid ⊕ Empty) := WirePos.frame
      ⟨Fin.val,Fin.val_injective⟩ 0 (Equiv.equivOfIsEmpty Empty (Fin 0))
    let w := (CertifiedSetupWords.words (fun _ => P) sid).atParam 0
    let lend := CertifiedSetupWords.lend (P := P) (Sid := Sid) 0
    List.ofFn <$> qLowerWith w lend p limit (ProbOracleComp.simulate (replace load)
      (HonestQPTAtomic.read (Lend := Empty) sid i h x)) =
    packedRead sid i (addressBits P Sid) (answerBits P) (h.outputBits P)
      (List.ofFn (GlobalLayout.encode sid h x)) := by
  dsimp only
  rw [word_read]
  unfold packedRead
  have he : List.ofFn (Fin.append (GlobalLayout.encode sid h x) (0 : Word (answerBits P))) =
      List.ofFn (GlobalLayout.encode sid h x) ++ List.replicate (answerBits P) false := by
    rw [List.ofFn_fin_append]
    exact congrArg (fun z => List.ofFn (GlobalLayout.encode sid h x) ++ z) (List.ofFn_const _ false)
  rw [he]
  have hr : List.ofFn (Fin.val : Fin (addressBits P Sid + answerBits P) → ℕ) =
      List.range (addressBits P Sid + answerBits P) := by
    simpa using (List.map_range_eq_ofFn (addressBits P Sid + answerBits P) id).symm
  simp only [CertifiedSetupWords.words, atParam, evalQuery, CertifiedSetupWords.channel, CertifiedSetupWords.request,
    evalRequest, CertifiedSetupWords.lend, lentPositions, WirePos.frame, Equiv.refl_symm,
    Function.Embedding.coeFn_mk, Function.Embedding.inl_apply, Nat.zero_add]
  change (fun z => _) <$> readPort false
    (encProd encBits (encList encUnary) (_,List.ofFn Fin.val))
      (List.ofFn Fin.val) (addressBits P Sid) _ = _
  rw [hr]
  congr 1
  · funext z
    exact SimQPT.nativeWord_prefix (Sid := Sid) h z
  · exact congrArg (fun wires => readPort false
      (encProd encBits (encList encUnary) (evalRequest sid i,wires))
      (List.range (addressBits P Sid + answerBits P)) (addressBits P Sid)
      (List.ofFn (GlobalLayout.encode sid h x) ++ List.replicate (answerBits P) false)) hr

end QromOT.BatchOT.Global.HonestQPTReadWord
