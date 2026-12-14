import QromOT.Efficiency.Simulator.Explicit.IdealPPT
import QromOT.Efficiency.Simulator.Explicit.DigestWord

/-! # Uniform native basis read at the explicit receiver deployment -/

noncomputable section
set_option backward.isDefEq.respectTransparency false
namespace QromOT.BatchOT.Global.SimQPTExplicit

open Cslib Cslib.Quantum Cslib.Probability Cslib.Crypto.Protocols.UC Cslib.Crypto.Protocols.UC.Quantum
open QromOT.BatchOTq SessionRouting GlobalLayout SimQPT CertifiedNetworkPorts CertifiedNetworkCodecs CertifiedSetupWords BasisGates
open Turing.MultiTapeTM ComputableInPolyTime DepWordInterface

variable {Sid : Type} [Session Sid] {F : ℕ → Params} (D : ∀ k, Fields (F k)) (sid : Sid)
  {AQ AR : ℕ → Type} {LA : (k : ℕ) → ℕ → AQ k → Type}
  (external : Computational.Presentation (fun k => LA k k) (fun k => netSpec (AQ k) (AR k)))

def receiverReadWord (aw bw vw : ℕ) (addr : List Bool) :
    FunctionOracleComp (DeviceOperation ⊕ (imported D sid external).Channel) (List Bool) :=
  let q := simulatorEval (F 0) Sid
  let w := (imported D sid external).atParam 0
  let wires := List.range (aw+bw)
  answerPrefix vw <$> readPort (w.channel q) (encProd encBits (encList encUnary) (w.request q,wires))
    wires aw (addr ++ List.replicate bw false)

theorem receiver_read_word_exact (k : ℕ) (h : HashPort) (a : Word (h.inputBits (F k)))
    (pos : WirePos (ReceiverRuntime.W (F k) Sid)) (limit : ℕ)
    (hp : ∀ j : ReceiverRuntime.Reg (F k) Sid, pos (.inl j) = j.val) :
    List.ofFn <$> lowerRuntime sid ((imported D sid external).atParam k)
      (importedLend D sid external k) pos limit (ReceiverRuntime.readNative sid h a) =
    receiverReadWord D sid external (addressBits (F k) Sid) (answerBits (F k)) (h.outputBits (F k))
      (List.ofFn (GlobalLayout.encode sid h a)) := by
  rw [lowerRuntime_read, encode_readAddress]
  unfold receiverReadWord
  have hr : List.ofFn (Fin.val : Fin (addressBits (F k) Sid + answerBits (F k)) → ℕ) =
      List.range (addressBits (F k) Sid + answerBits (F k)) := by
    simpa using (List.map_range_eq_ofFn (addressBits (F k) Sid + answerBits (F k)) id).symm
  have hb : (List.ofFn fun j : ReceiverRuntime.Reg (F k) Sid => pos (.inl j)) =
      List.range (addressBits (F k) Sid + answerBits (F k)) := by
    rw [show (fun j : ReceiverRuntime.Reg (F k) Sid => pos (.inl j)) = Fin.val from funext hp,hr]
  have hLoan : lentPositions pos
      (importedLend D sid external k (simulatorEval (F k) Sid)) Function.Embedding.inl =
      List.range (addressBits (F k) Sid + answerBits (F k)) := by
    exact hb
  rw [hLoan]
  change answerPrefix _ <$> readPort _ _ (List.ofFn fun j : ReceiverRuntime.Reg (F k) Sid => pos (.inl j)) _ _ = _
  rw [hb]
  rfl

theorem receiver_read_word_ppt {X : Type} {i : X ↪ List Bool} {aw bw nw : X → ℕ}
    {addr : X → List Bool} (a : ComputableInPolyTime aw i encUnary)
    (b : ComputableInPolyTime bw i encUnary) (n : ComputableInPolyTime nw i encUnary)
    (haddr : ComputableInPolyTime addr i encBits) :
    IsOraclePPTOn i encBits (fun x => receiverReadWord D sid external (aw x) (bw x) (nw x) (addr x)) := by
  let w := (imported D sid external).atParam 0
  let q := simulatorEval (F 0) Sid
  have hw := ComputableInPolyTime.range.comp (unary_add' a b)
  exact simulator_read_ppt (w.channel q) ((const (w.request q)).prod hw |>.encoding_comp)
    hw a (bitsAppend haddr ((bitsReplicate false).comp b)) n

end QromOT.BatchOT.Global.SimQPTExplicit
