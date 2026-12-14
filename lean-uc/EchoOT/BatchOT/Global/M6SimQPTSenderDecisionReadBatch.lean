import EchoOT.BatchOT.Global.M6PortBatch
import EchoOT.BatchOT.Global.M6SimQPTExplicitSenderFirst
import EchoOT.BatchOT.Global.M6SimQPTSparseWord

/-! Sender sparse reads with the stock default on invalid replies. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2300000
namespace EchoOT.BatchOT.Global.M6SimQPTExplicit

open Cslib Cslib.Quantum Cslib.Probability Cslib.Crypto.Protocols.UC.Quantum
open EchoOT.BatchOTq Compact SessionRouting BasisGates M6SimLower
open M6SimQPT (readTape wordLoop_eq_typed)
open M6HonestQPTSparse M6HonestQPTRecord M6HonestQPTReadWord
open M6NetworkPorts Turing.MultiTapeTM ComputableInPolyTime

variable {Sid : Type} [Session Sid] {F : ℕ → Params}
variable {Ch : Type}
variable (sid : Sid) (R : ReadFields F sid)
    (fetch : ℕ → List Bool → FunctionOracleComp (DeviceOperation ⊕ Ch) (List Bool))

def senderReadStep (k : ℕ) (key : List Bool) (_ : List (List Bool)) :=
  M6PortBatch.step sid R fetch k key []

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
  exact wordLoop_ppt _ ha hi ((M6PortBatch.step_ppt sid R fetch hf hk).preprocess dropHist) _ hsize
    (by
      intro x key hist v hv
      unfold senderReadStep M6PortBatch.step at hv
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
  simp only [senderReadStep,M6PortBatch.step,R.fallback_exact,R.valid_exact,hfetch,Functor.map_map]
  congr 1
  funext raw
  exact checkedRecord_exact sid (R.fallback k) x [] raw

end EchoOT.BatchOT.Global.M6SimQPTExplicit
