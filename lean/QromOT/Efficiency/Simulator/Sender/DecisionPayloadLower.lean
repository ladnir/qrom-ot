import QromOT.Efficiency.Simulator.Sender.DecisionPairsPPT

/-! Connect the encoded extraction to the actual stamped sender read and payload program. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
namespace QromOT.BatchOT.Global.SimQPTExplicit

open Cslib Cslib.Quantum Cslib.Probability Cslib.Crypto.Protocols.UC Cslib.Crypto.Protocols.UC.Quantum
open QromOT.BatchOT QromOT.BatchOTq QromOT.BatchOTq.Sender Compact CorruptSender
open CertifiedNetworkCodecs CertifiedNetworkPorts HonestQPTState HonestQPTField
open HonestQPTReadWord HonestQPTRecord BasisGates CertifiedSimLower
open SimQPT (SimImport SimQuery SimLending readTape)
open Turing.MultiTapeTM

variable {Sid : Type} [Session Sid] {F : ℕ → Params} {D : ∀ k, Fields (F k)}
  {T : ∀ k, TapeFields (F k)}

def senderPairs (d : Defaults P) (sid : Sid) (fin : SimFin P) (Y : P.Flight6) :
    SenderRuntime.Runtime P Sid P.Pairs := do
  let t ← readTape (senderMain d sid)
    (readOrder (Finset.univ.image (SimSender.outAddress Y.1 fin))) []
  pure (simPairs ((HonestQPTSparse.table d.table t).out Y.1) fin.D fin.ystar fin.u Y.2)

theorem lowerSender_main (d : Defaults P) (sid : Sid) (w : WordInterface (SimImport P Sid))
    {card : SimQuery P Sid → ℕ} (lend : ∀ j, SimLending P Sid j ≃ Fin (card j))
    (pos : WirePos (ReceiverRuntime.W P Sid)) (limit : ℕ) (x : P.Addr) :
    lowerSender sid w lend pos limit (senderMain d sid x) =
      (fun raw => (Function.partialInv (mainEnc P x) raw).getD (d.table x)) <$>
        lowerSender sid w lend pos limit (SenderRuntime.readNative sid .main (code P.Addr x)) := by
  rw [senderMain,lowerSender_bind,map_eq_pure_bind]
  rfl

theorem senderPayloadWord_lower (sid : Sid) (R : ReadFields F sid) (A : Algebra F D) (B : Crypto F D T)
    (k : ℕ) (d : Defaults (F k)) (hdefault : d.table = R.fallback k)
    (w : WordInterface (SimImport (F k) Sid)) {card : SimQuery (F k) Sid → ℕ}
    (lend : ∀ j, SimLending (F k) Sid j ≃ Fin (card j))
    (pos : WirePos (ReceiverRuntime.W (F k) Sid)) (limit : ℕ)
    (fetch : ℕ → Word → FunctionOracleComp (DeviceOperation ⊕ w.Channel) Word)
    (hfetch : ∀ x : (F k).Addr, fetch k (keyWord sid x) = List.ofFn <$>
      lowerSender sid w lend pos limit (SenderRuntime.readNative sid .main (code (F k).Addr x)))
    (fin : SimFin (F k)) (Y : (F k).Flight6) :
    senderPayloadWord sid R A B fetch k (word (F k).labCode fin.D)
      (word ((F k).labCode.pi (F k).n) fin.ystar) (word (choice (F k)) fin.u)
      (word (F k).outSaltCode Y.1) (word (pairs (F k) (D k)) Y.2) =
    word (pairs (F k) (D k)) <$> lowerSender sid w lend pos limit (senderPairs d sid fin Y) := by
  rw [senderPayloadWord_exact sid R A B fetch k fin Y _ hfetch]
  simp only [senderPairs,lowerSender_bind,lowerSender_readTape,lowerSender_pure,lowerSender_main,hdefault,map_bind,map_pure]
  rw [map_eq_pure_bind]

end QromOT.BatchOT.Global.SimQPTExplicit
