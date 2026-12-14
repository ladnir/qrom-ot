import EchoOT.BatchOT.Global.ReceiverReduced

/-! # Hosted local FS ideal state for a single activation -/

noncomputable section
set_option backward.isDefEq.respectTransparency false
namespace EchoOT.BatchOT.Global.ReceiverDenseHost
open Cslib Cslib.Quantum Cslib.Crypto.Protocols.UC Cslib.Crypto.Protocols.UC.Quantum
open EchoOT.BatchOTq Compact FS FS.ReceiverExchange FixedTables ReceiverLocalPorts
open ReceiverReduced (QState)

variable {P : Params} {V Ref : Type} [Wires V] [Fintype Ref] [DecidableEq Ref]
  [Nonempty P.Table] [Nonempty P.Offset] [Nonempty P.Salt] [Nonempty P.OutSalt] [Nonempty P.Seed]

abbrev Reg := Empty ⊕ (Empty ⊕ Empty)

def joint (encS : ProbComp P.EncCoins) (T : Tables P) (s : QState (ReceiverIdeal.Data P) V Ref) :
    St encS × DeviceState (Wires.card (V ⊕ Reg)) Ref Unit :=
  (represent encS T s.1,zeroExtend s.2 (Wires.card Reg))

theorem device (encS : ProbComp P.EncCoins) (κ : ℕ) (T : Tables P)
    (op : QOp V) (s : QState (ReceiverIdeal.Data P) V Ref) :
    (ReceiverReduced.act encS T (.inl op) s).map (Prod.map id (joint encS T)) =
      QMachine.closedCall (dense encS κ) V Ref (.inl op) (joint encS T s) := by
  rcases s with ⟨s,d⟩
  rw [QMachine.closedCall_inl]
  have eq := ReceiverIndependentProgramming.closedHandler_scratch (O := Reg) op d
  change _ = (closedHandler (V ⊕ Reg) (.inl (op.map Function.Embedding.inl))
    (zeroExtend d (Wires.card Reg))).map _
  rw [← eq, ReceiverReduced.act, PMF.map_comp,PMF.map_comp]
  rfl

theorem party (encS : ProbComp P.EncCoins) (κ : ℕ) (T : Tables P)
    (i : Fin 2) (x : BatchInput P) (e : LP P (i,x) ↪ V) (s : QState (ReceiverIdeal.Data P) V Ref) :
    (ReceiverReduced.act encS T (.inr ⟨.inl (i,x),e⟩) s).map (Prod.map id (joint encS T)) =
      QMachine.closedCall (dense encS κ) V Ref (.inr ⟨.inl (i,x),e⟩) (joint encS T s) := by
  rcases s with ⟨u,d⟩
  erw [ReceiverIdealExecution.closedParty _ _ _ _ _ _ _ (ReceiverLocalPorts.partyStep encS κ _ i x)]
  simp only [ReceiverReduced.act,PMF.pure_map]
  rfl

theorem rejected (encS : ProbComp P.EncCoins) (κ : ℕ) (T : Tables P)
    (p : Fin 2 × BatchInput P) (e : LP P p ↪ V) (s : QState (ReceiverIdeal.Data P) V Ref) :
    (ReceiverReduced.act encS T (.inr ⟨.inr (.inl p),e⟩) s).map (Prod.map id (joint encS T)) =
      QMachine.closedCall (dense encS κ) V Ref (.inr ⟨.inr (.inl p),e⟩) (joint encS T s) := by
  erw [ReceiverIdealExecution.closedParty _ _ _ _ _ _ _ (show
    ((dense encS κ).handle (.inr (.inl p))).run (represent encS T s.1) =
      pure (.inl none,represent encS T s.1) from rfl)]
  simp only [ReceiverReduced.act,PMF.pure_map]
  rfl

theorem hash (encS : ProbComp P.EncCoins) (κ : ℕ) (T : Tables P) (h : HashPort)
    (e : FS.lend P (h.command P) ↪ V) (s : QState (ReceiverIdeal.Data P) V Ref) :
    (ReceiverReduced.act encS T (.inr ⟨.inr (.inr (h.command P)),e⟩) s).map
      (Prod.map id (joint encS T)) =
      QMachine.closedCall (dense encS κ) V Ref (.inr ⟨.inr (.inr (h.command P)),e⟩) (joint encS T s) := by
  rcases s with ⟨u,d⟩
  let f := (h.wires P).trans (Equiv.emptySum Empty _).toEmbedding
  let U := xorGate (Programmable.portAnswer (ReceiverIdeal.currentTables T u.1) h)
  have hstep : ((dense encS κ).handle (.inr (.inr (h.command P)))).run (represent encS T u) =
      (do WriteExecution.evalOn (f.trans Function.Embedding.inr) U; pure (.inr none,represent encS T u)) := by
    have he := hashStep encS κ (represent encS T u) h
    cases h <;> exact he
  erw [ReceiverIdealExecution.closedGate (dense encS κ) (.inr (.inr (h.command P))) e f U _ _ _ hstep]
  have he := ReceiverIndependentProgramming.closedHandler_scratch (O := Reg)
    (⟨_,f.trans e,.unitary U⟩ : QOp V) d
  change _ = (closedHandler (V ⊕ Reg) (.inl (QOp.map Function.Embedding.inl ⟨_,f.trans e,.unitary U⟩))
    (zeroExtend d (Wires.card Reg))).map _
  rw [← he, PMF.map_comp]
  cases h <;> simp only [HashPort.command, ReceiverReduced.act, ReceiverReduced.xor,PMF.map_comp] <;> rfl

end EchoOT.BatchOT.Global.ReceiverDenseHost
