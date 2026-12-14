import EchoOT.BatchOT.Global.M6HonestQPTReadWord
import EchoOT.BatchOT.Global.M6HonestQPTRecordRead

/-! Complete uniform primitive for the sparse main-table loop. -/

noncomputable section
set_option backward.isDefEq.respectTransparency false
namespace EchoOT.BatchOT.Global.M6HonestQPTReadWord

open Cslib Cslib.Quantum Cslib.Probability Cslib.Crypto.Protocols.UC Cslib.Crypto.Protocols.UC.Quantum
open EchoOT.BatchOTq SessionRouting GlobalLayout BasisGates M6SimLower M6HonestQPTRead
open Turing.MultiTapeTM ComputableInPolyTime DepWordInterface
open M6HonestQPTRecord M6HonestQPTSparse

variable {Sid : Type} [Session Sid]

def mainRead (sid : Sid) (i : Fin 2) (aw bw vw : ℕ) (key default : List Bool)
    (history : List (List Bool)) (valid : List Bool → Bool) :
    FunctionOracleComp (DeviceOperation ⊕ Bool) (List Bool) :=
  (fun raw => checkedRecord aw vw bw key default raw history (valid raw)) <$>
    packedRead sid i aw bw vw key

theorem mainRead_lift {α : Type} {input : α ↪ List Bool} (sid : Sid) (i : Fin 2)
    {aw bw vw : α → ℕ} {key default : α → List Bool} {history : α → List (List Bool)}
    {valid : α → List Bool → Bool}
    (ha : ComputableInPolyTime aw input encUnary) (hb : ComputableInPolyTime bw input encUnary)
    (hv : ComputableInPolyTime vw input encUnary) (hx : ComputableInPolyTime key input encBits)
    (hd : ComputableInPolyTime default input encBits)
    (hh : ComputableInPolyTime history input (encList encBits))
    (ht : ComputableInPolyTime (fun p : α × List Bool => valid p.1 p.2) (encProd input encBits) encBool) :
    IsOraclePPTOn input encBits (fun x => mainRead sid i (aw x) (bw x) (vw x) (key x) (default x)
      (history x) (valid x)) := by
  let first := ComputableInPolyTime.fst input encBits
  exact (packedRead_lift sid i ha hb hv hx).map_with
    (checkedRecord_lift (ha.comp first) (hv.comp first) (hb.comp first) (hx.comp first)
      (hd.comp first) (ComputableInPolyTime.snd _ _) (hh.comp first) ht)

theorem mainRead_bound (sid : Sid) (i : Fin 2) (aw bw vw : ℕ) (key default : List Bool)
    (history : List (List Bool)) (valid : List Bool → Bool) (h : vw ≤ bw) (v : List Bool)
    (hs : v ∈ OracleComp.support (mainRead sid i aw bw vw key default history valid)) :
    v.length ≤ aw + bw := by
  obtain ⟨raw,_,rfl⟩ := OracleComp.mem_supportWith_map_iff.mp hs
  exact checkedRecord_bound aw vw bw key default raw history (valid raw) h

theorem mainRead_exact {P : Params} (sid : Sid) (i : Fin 2) (d : P.Table) (x : P.Addr)
    (t : List (Entry P)) (limit : ℕ) :
    let pos : WirePos (ReceiverReal.Reg P Sid ⊕ Empty) := WirePos.frame
      ⟨Fin.val,Fin.val_injective⟩ 0 (Equiv.equivOfIsEmpty Empty (Fin 0))
    let w := (M6SetupWords.words (fun _ => P) sid).atParam 0
    let lend := M6SetupWords.lend (P := P) (Sid := Sid) 0
    mainRead sid i (addressBits P Sid) (answerBits P) P.w (keyWord sid x)
      (List.ofFn (Compact.mainEnc P x (d x))) (t.map (entry sid)) (M6SimQPT.mainValid x) =
      (fun raw : Word P.w => entry sid ⟨x,(Function.partialInv (Compact.mainEnc P x) raw).getD (table d t x)⟩) <$>
        qLowerWith w lend pos limit (ProbOracleComp.simulate (replace load)
          (M6HonestQPTAtomic.read (Lend := Empty) sid i .main (code P.Addr x))) := by
  dsimp only
  have he := packedRead_exact sid i HashPort.main (code P.Addr x) limit
  change _ = packedRead sid i (addressBits P Sid) (answerBits P) P.w (keyWord sid x) at he
  rw [mainRead, ← he, Functor.map_map]
  congr 1
  funext raw
  exact checkedRecord_exact sid d x t raw

end EchoOT.BatchOT.Global.M6HonestQPTReadWord
