import EchoOT.BatchOT.Global.M6HonestQPTCheckCommit
import EchoOT.BatchOT.Global.M6HonestQPTTagCheckPPT

/-! Receiver confirmation activation and its exact packed-state transition. -/

noncomputable section
set_option backward.isDefEq.respectTransparency false
namespace EchoOT.BatchOT.Global.M6HonestQPTTags

open Cslib Cslib.Quantum Cslib.Probability Cslib.Crypto.Protocols.UC.Quantum
open EchoOT.BatchOT EchoOT.BatchOTq M6NetworkPorts M6NetworkCodecs M6HonestQPTState
open M6HonestQPTReadWord M6HonestQPTField M6HonestQPTDispatch
open M6HonestQPTFrame hiding Word
open M6HonestQPTFirst (recvTapeAt recvTapeAt_exact LocalWidths)

variable {Sid : Type} [Session Sid] {F : ℕ → Params}
  {D : ∀ k, Fields (F k)} {T : ∀ k, TapeFields (F k)}

def checkActivation (sid : Sid) (R : ReadFields F sid) (A : Algebra F D) (B : Crypto F D T)
    (I : CheckIndex F D) (seed : ∀ k, (F k).Seed) (k : ℕ) (s : Word) :
    FunctionOracleComp (DeviceOperation ⊕ Bool) (Word × Word) :=
  confirmResult A B k s <$>
    checkFlight sid R A B I seed k (recvTapeAt (T := T) (D := D) k s)
      (digestAt (T k) (D k) s) (packetAt (T k) (D k) s) (tagsAt (T k) (D k) s)

theorem checkActivation_exact [∀ k, Nonempty (F k).Seed]
    (sid : Sid) (R : ReadFields F sid) (A : Algebra F D) (B : Crypto F D T)
    (I : CheckIndex F D) (seed : ∀ k, (F k).Seed) (k limit : ℕ)
    (start : Bool) (s : OTReal.Local (F k)) (d : BitVec (F k).wb) (f4 : (F k).Flight4)
    (σ : (F k).Choice) (hd : s.receiver = .checking d) (h4 : s.sender.fromSender = some (.response f4))
    (hc : s.choice = some σ) :
    checkActivation sid R A B I seed k (word (localState (F k) (T k) (D k)) s) =
      (fun x => (word (realReply (F k) (D k)) x.1,word (localState (F k) (T k) (D k)) x.2)) <$>
        ProbOracleComp.simulate (rawInterpret (F k) sid 1 limit)
          (M6HonestQPTSeed.receiver (seed k) (R.fallback k) start s) := by
  rw [checkActivation,recvTapeAt_exact,digestAt_exact _ _ _ _ hd,packetAt_exact _ _ _ _ h4,
    tagsAt_exact _ _ _ _ h4,checkFlight_exact]
  have hf : recvFlight start s = .check d f4 σ := by rw [recvFlight,hd,h4,hc]
  unfold M6HonestQPTSeed.receiver recvWith
  rw [hf]
  simp only [ProbOracleComp.simulate_bind,Functor.map_map,map_bind]
  rw [← bind_pure_comp]
  apply bind_congr
  intro b
  rw [confirmResult_exact _ _ _ _ _ hc]
  cases b <;> rfl

end EchoOT.BatchOT.Global.M6HonestQPTTags
