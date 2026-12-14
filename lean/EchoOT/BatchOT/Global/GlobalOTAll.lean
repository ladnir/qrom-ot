import EchoOT.BatchOT.Global.GlobalOT
import EchoOT.BatchOT.Global.OTBothExecution

/-! # Global four-round OT for every static corruption set -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
namespace EchoOT.BatchOT.Global.OTSecurity
open Cslib Cslib.Quantum Cslib.Crypto Cslib.Crypto.Protocols.UC Cslib.Crypto.Protocols.UC.Quantum
open EchoOT.BatchOTq GlobalLayout Programmable ReceiverDummy
variable {P : Params} {Sid AQ AR : Type} [Session Sid] [DecidableEq Sid] {LA : ℕ → AQ → Type}
  [Nonempty P.Table] [Nonempty P.Seed] [Nonempty P.OutSeed] [Nonempty P.RowPub]
  [Nonempty {Δ : P.L // P.π Δ = 1}] [Nonempty P.Salt] [Nonempty P.Offset] [Nonempty P.OutSalt]

/-- With both parties corrupted, only the adversary's public mailbox appears. -/
def simulatorAll (sid : Sid) (encS : ProbComp P.EncCoins) (keyS : ProbComp P.KeyCoins)
    (cfg : CorruptSender.SimConfig P) (H : Receiver.Rows.RowHiding P) (A : Adv P Sid AQ AR LA) :
    OTReceiverTransport.IAdv P Sid AQ AR LA where
  Reg κ := A.Reg κ ⊕ ReceiverRuntime.Reg P Sid
  machine κ C := if C = Finset.univ then (OTSimulator.fold A (OTBoth.relay P Sid)) κ C
    else (OTSimulator.simulator sid encS keyS cfg H A) κ C

/-- Combine the three nontrivial bounds with exact equality for a fully
corrupted session. -/
def allCasesBound (f : Case → ℝ) (C : Finset (Fin 2)) : ℝ :=
  if C = ∅ then f .honest else if C = {0} then f .sender else if C = {1} then f .receiver else 0

private theorem cases_exhaustive (C : Finset (Fin 2)) :
    C = Finset.univ ∨ ∃ j : Case, C = j.parties := by
  have h : ∀ D : Finset (Fin 2), D = Finset.univ ∨ D = ∅ ∨ D = {0} ∨ D = {1} := by decide
  rcases h C with h | h | h | h
  · exact Or.inl h
  · exact Or.inr ⟨.honest,h⟩
  · exact Or.inr ⟨.sender,h⟩
  · exact Or.inr ⟨.receiver,h⟩

/-- A single simulator for every environment and static corruption set.
The hypothesis on queries charges both the adversary and the environment.
The concrete key-game term names the reduction; its running time is a
separate obligation. -/
theorem exists_simulator_all (sid : Sid) (encS : ProbComp P.EncCoins) (keyS : ProbComp P.KeyCoins)
    (cfg : CorruptSender.SimConfig P) (H : Receiver.Rows.RowHiding P) {p : ℝ}
    (h : Assumptions encS keyS cfg H p) :
    ∀ (A : Adv P Sid AQ AR LA), ∃ S : OTReceiverTransport.IAdv P Sid AQ AR LA,
      ∀ (Z : Env P Sid AQ AR LA) (C : Finset (Fin 2)) (κ : ℕ) (z : List Bool) (Q : ℕ) (c : ℝ),
      0 < c → OracleComp.IsCostBounded (portCost ReceiverPublicCaller.price) ((OTFold.caller A C Z) κ z) Q →
      |((qgExec (ReceiverReal.publicSetup (P := P) (Sid := Sid)) (OTReal.protocol sid encS keyS)
        A C Z κ z) true).toReal -
        ((SetupPorts.exec (canonicalSetup P Sid) (OTEndpoint.endpoint (addressBits P Sid) (answerBits P) sid)
          S C Z κ z) true).toReal| ≤ allCasesBound (bound sid encS keyS H h.sound p c A Z κ z Q) C := by
  intro A
  refine ⟨simulatorAll sid encS keyS cfg H A,?_⟩
  intro Z C κ z Q c hc hq
  rcases cases_exhaustive C with rfl | ⟨j,rfl⟩
  · have he := OTBoth.exactExecution sid encS keyS A Z κ z
    have he' : SetupPorts.exec (canonicalSetup P Sid)
            (OTEndpoint.endpoint (addressBits P Sid) (answerBits P) sid) (simulatorAll sid encS keyS cfg H A)
            Finset.univ Z κ z = _ := Eq.symm he
    rw [he']
    simp only [sub_self,abs_zero]
    change (0 : ℝ) ≤ 0
    exact le_rfl
  · have ha : allCasesBound (bound sid encS keyS H h.sound p c A Z κ z Q) j.parties =
        bound sid encS keyS H h.sound p c A Z κ z Q j := by cases j <;> rfl
    rw [ha]
    have he : SetupPorts.exec (canonicalSetup P Sid) (OTEndpoint.endpoint (addressBits P Sid) (answerBits P) sid)
        (simulatorAll sid encS keyS cfg H A) j.parties Z κ z =
        ideal sid (OTSimulator.simulator sid encS keyS cfg H A) j Z κ z := by
      cases j <;> rfl
    rw [he]
    exact simulator_bound sid encS keyS cfg H h A Z j κ z Q c hc hq

end EchoOT.BatchOT.Global.OTSecurity
