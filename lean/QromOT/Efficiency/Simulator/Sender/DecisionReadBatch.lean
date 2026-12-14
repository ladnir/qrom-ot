import QromOT.Efficiency.Execution.PortBatch
import QromOT.Efficiency.Simulator.Explicit.SenderFirst
import QromOT.Efficiency.Simulator.SparseWord

/-! Sender sparse reads with the stock default on invalid replies. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2300000
namespace QromOT.BatchOT.Global.SimQPTExplicit

open Cslib Cslib.Quantum Cslib.Probability Cslib.Crypto.Protocols.UC.Quantum
open QromOT.BatchOTq Compact SessionRouting BasisGates CertifiedSimLower
open SimQPT (readTape wordLoop_eq_typed)
open HonestQPTSparse HonestQPTRecord HonestQPTReadWord
open CertifiedNetworkPorts Turing.MultiTapeTM ComputableInPolyTime

variable {Sid : Type} [Session Sid] {F : ℕ → Params}
variable {Ch : Type}
variable (sid : Sid) (R : ReadFields F sid)
    (fetch : ℕ → List Bool → FunctionOracleComp (DeviceOperation ⊕ Ch) (List Bool))

def senderReadStep (k : ℕ) (key : List Bool) (_ : List (List Bool)) :=
  CertifiedPortBatch.step sid R fetch k key []

def senderReadBatch (k : ℕ) (keys initial : List (List Bool)) :=
  Prod.snd <$> OracleComp.iterate keys.length (wordStep (senderReadStep sid R fetch) k)
    (keys,initial)

theorem senderReadBatch_ppt [DecidableEq Ch]
    (hf : IsOraclePPTOn (encProd encUnary encBits) encBits (fun p : ℕ × List Bool => fetch p.1 p.2))
    {X : Type} {enc : X ↪ List Bool} {k : X → ℕ} {keys init : X → List (List Bool)}
    (hk : ComputableInPolyTime k enc encUnary)
    (ha : ComputableInPolyTime keys enc (encList encBits))
    (hi : ComputableInPolyTime init enc (encList encBits)) :
    IsOraclePPTOn enc (encList encBits) (fun x => senderReadBatch sid R fetch (k x) (keys x) (init x)) := by
  let E := encProd enc (encProd encBits (encList encBits))
  have dropHist : ComputableInPolyTime
      (fun x : X × List Bool × List (List Bool) => (x.1,x.2.1,([] : List (List Bool)))) E E := by
    realize_ppt
  have hsize := (unary_add' (R.addressWidth.comp hk) (R.answerWidth.comp hk)).polyBounded
  exact wordLoop_ppt _ ha hi ((CertifiedPortBatch.step_ppt sid R fetch hf hk).preprocess dropHist) _ hsize
    (by
      intro x key hist v hv
      unfold senderReadStep CertifiedPortBatch.step at hv
      obtain ⟨raw,_,rfl⟩ := OracleComp.mem_supportWith_map_iff.mp hv
      exact checkedRecord_bound _ _ _ _ _ _ _ _ (Nat.le_max_left _ _))

theorem senderReadBatch_exact (k : ℕ) (xs : List (F k).Addr) (t : List (Entry (F k)))
    (read : (x : (F k).Addr) → FunctionOracleComp (DeviceOperation ⊕ Ch) (BitString (F k).w))
    (hfetch : ∀ x, fetch k (keyWord sid x) = List.ofFn <$> read x) :
    senderReadBatch sid R fetch k (xs.map (keyWord sid)) (t.map (entry sid)) =
      List.map (entry sid) <$> readTape
        (fun x => (fun raw => (Function.partialInv (mainEnc (F k) x) raw).getD (R.fallback k x)) <$> read x)
        xs t := by
  rw [senderReadBatch,List.length_map]
  refine wordLoop_eq_typed k _ _ _ _ ?_ xs t
  intro x t
  simp only [senderReadStep,CertifiedPortBatch.step,R.fallback_exact,R.valid_exact,hfetch,Functor.map_map]
  congr 1
  funext raw
  exact checkedRecord_exact sid (R.fallback k) x [] raw

end QromOT.BatchOT.Global.SimQPTExplicit
