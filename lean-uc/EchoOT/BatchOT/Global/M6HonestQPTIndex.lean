import EchoOT.BatchOT.Global.M6HonestQPTReadStages
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Log
import CslibFrontier.Computability.Machines.Turing.MultiTape.Internal.PolyTimeListToBits

/-! Uniform little-endian words for row and output indices. -/

noncomputable section
namespace EchoOT.BatchOT.Global.M6HonestQPTAddrWord

open Cslib Cslib.Quantum Cslib.Crypto.Protocols.UC Cslib.Crypto.Protocols.UC.Quantum
open EchoOT.BatchOTq M6NetworkPorts
open Turing.MultiTapeTM ComputableInPolyTime

def index (width j : ℕ) : List Bool := (List.range width).map j.testBit

theorem index_exact (width j : ℕ) : index width j = List.ofFn (BitCode.natBits width j) := by
  rw [index,List.map_range_eq_ofFn]
  apply congrArg List.ofFn
  funext i
  simp [BitCode.natBits,BitVec.getElem_eq_testBit_toNat,Nat.testBit_mod_two_pow,i.isLt]

theorem rowIndex_exact (P : Params) (i : P.Row) :
    index (Nat.clog 2 (Fintype.card P.Row)) (P.rowEnum i).val = word (rowCode P) i := by
  rw [index_exact]
  rfl

theorem outIndex_exact (P : Params) (i : Fin P.n) :
    index (Nat.clog 2 P.n) i.val = word (outIxCode P) i := by
  rw [index_exact]
  rfl

theorem index_lift {α : Type} {input : α ↪ List Bool} {w j : α → ℕ}
    (hw : ComputableInPolyTime w input encUnary) (hj : ComputableInPolyTime j input encUnary) :
    ComputableInPolyTime (fun a => index (w a) (j a)) input encBits := by
  let E := encProd input encUnary
  have hd : ComputableInPolyTime (fun p : α × ℕ => (j p.1).testBit p.2) E encBool :=
    ComputableInPolyTime.binary_testBit
      ((ComputableInPolyTime.unary_to_binary.comp hj).comp (ComputableInPolyTime.fst _ _))
      (ComputableInPolyTime.snd _ _)
  exact listToBits.comp (mapWithInput (f := fun a b => (j a).testBit b)
    (ComputableInPolyTime.range.comp hw) hd)

theorem indexWidth {α : Type} {input : α ↪ List Bool} {n : α → ℕ}
    (hn : ComputableInPolyTime n input encUnary) :
    ComputableInPolyTime (fun a => Nat.clog 2 (n a)) input encUnary :=
  (ComputableInPolyTime.unary_clog_const 2).comp hn

end EchoOT.BatchOT.Global.M6HonestQPTAddrWord
