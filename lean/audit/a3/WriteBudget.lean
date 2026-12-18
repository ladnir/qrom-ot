import QromOT.Grouped.Certified


/-! # Simulator eligibility, tester carry and caller budgets -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1600000
set_option synthInstance.maxSize 4096
namespace QromOT.BatchOT.Grouped.Lattice.Certified
open Cslib Cslib.Quantum Cslib.Crypto Cslib.Crypto.Protocols.UC Cslib.Crypto.Protocols.UC.Quantum
open Cslib.Crypto.Protocols.UC.Quantum.Computational
open Cslib.Crypto.Protocols.UC.GlobalPort (Stamped Inside)
open Cslib.Crypto.Protocols.UC.ProgrammableRO (Position)
open Cslib.Crypto.Protocols.UC.Quantum.ProgrammableRO (Request held)
open QromOT.BatchOTq QromOT.BatchOT.Grouped.Shape QromOT.BatchOT.Grouped.Shape.Encoding
open FS.Growing FS.Growing.Regev
open scoped Classical NNReal
open Turing.MultiTapeTM
variable {Sid : Type} [Fintype Sid] [DecidableEq Sid]
  (E : ∀ k, (shape k).Encoding Sid) (sid : Sid)

variable (port : SetupPort E)
variable {AQ AR : ℕ → Type} {LA : (k : ℕ) → ℕ → AQ k → Type}
  (external : Presentation (fun k => LA k k) (fun k => netSpec (AQ k) (AR k)))
variable (party : PartyPort)
variable (raw : RawPort realNetwork) (iraw : RawPort idealNetwork)
  (rwords : DepWordInterface (fun k => netSpec
    (RoutedNetQ 2 (BatchInput (batch k)) (shape k).Schedule)
    (RoutedNetR (OTOutput (batch k).Output) (Option (shape k).Message))))

open DepWordInterface Computational.Global in
/-- A3-B: `caller_budget` with the write-length budget `clean_run` consumes. -/
theorem caller_budget_write
    (normP : party.words.UniformNormalization) (normG : port.words.UniformNormalization)
    (cardP : HasLendCard 2 party.words party.card) (cardG : HasLendCard 2 port.words port.card)
    {cap : ℕ → ℕ} (hcap : PolynomiallyBounded cap)
    (fits : ∀ k q r, ((exports (deployment E sid port)
      (boundary (LA := LA) external party)).reply k q r).length ≤ cap k)
    (fitsI : ∀ k q r, ((imports (source E sid port (LA := LA) external party raw rwords)).reply k q r).length ≤ cap k)
    (hwrite : ∀ k c (ws : Cslib.Crypto.Protocols.UC.ProgrammableRO.Writes (shape k).Value),
      ws.length ≤ (port.words.request k (c, .program ws)).length)
    (A : Computational.Global.Adversary (deployment E sid port)
      (boundary (LA := LA) external party) realNetwork)
    (hA : (source E sid port (LA := LA) external party raw rwords).Eligible A)
    (C : Finset (Fin 2))
    (Z : Computational.Global.Tester (deployment E sid port) (boundary (LA := LA) external party) C)
    (hZ : (source E sid port (LA := LA) external party raw rwords).Tests A C Z)
    (z : ℕ → List Bool) (hz : PolynomiallyBounded fun k => (z k).length) :
    ∃ a : QuantumAdvice, (fixedCaller A Z z).IsQPTWithAdvice
        (imports (source E sid port (LA := LA) external party raw rwords))
        (lendSum (lendSum party.lend (realRouted (LA := LA) external party raw rwords).lend) port.lend)
        a.interleave ∧
      ∃ T : ℕ → ℕ, PolynomiallyBounded T ∧ ∀ k,
        OracleComp.IsCostBounded ((E k).count _)
          (Global.AuthenticatedAbsorb.joint (A k) C (Z k) k (z k)) (T k) ∧
        OracleComp.IsCostBounded (portCost (fun _ => 1))
          (Global.AuthenticatedAbsorb.joint (A k) C (Z k) k (z k)) (T k) ∧
        OracleComp.IsCostBounded (portCost Direct.writePrice)
          (Global.AuthenticatedAbsorb.joint (A k) C (Z k) k (z k)) (T k * T k) := by
  have hlift : liftQPT (source E sid port (LA := LA) external party raw rwords) A :=
    QromOT.BatchOT.Global.CertifiedGlobalLift.isDepQPTFamily hA.1 normP normG cardP cardG
  obtain ⟨b,hb⟩ := hcap.exists_polynomial_le
  obtain ⟨a,ha⟩ := hZ.advised_absorption hlift z
    (cap_of_reply_polynomial A Z _ b (fun k q r => (fits k q r).trans (hb k).2))
  refine ⟨a,ha,?_⟩
  obtain ⟨T,hT,h⟩ := port_budget_of_advice ha hcap fitsI z hz
  refine ⟨T,hT,fun k => ⟨?_,?_,?_⟩⟩
  · have key : ∀ cost, (∀ q, cost q ≤ 1) →
        (E k).count ((Global.AuthenticatedAbsorb.joint (A k) C (Z k)).Reg k) = portCost cost →
        OracleComp.IsCostBounded ((E k).count _)
          (Global.AuthenticatedAbsorb.joint (A k) C (Z k) k (z k)) (T k) := by
      intro cost hle hc
      have h1 := h k cost 1 (fun q _ => hle q)
      rw [Nat.mul_one] at h1
      rw [hc]
      exact h1
    refine key (fun q => match q with | .inr (_, .eval) => 1 | _ => 0) ?_ ?_
    · intro q; split <;> simp
    · funext q
      rcases q with n|op|⟨i|⟨c,_|ws⟩,e⟩ <;> rfl
  · have h1 := h k (fun _ => 1) 1 (fun _ _ => le_rfl)
    rw [Nat.mul_one] at h1
    exact h1
  · refine h k Direct.writePrice (T k) ?_
    rintro (i | ⟨c, _ | ws⟩) hq
    · exact Nat.zero_le _
    · exact Nat.zero_le _
    · exact (hwrite k c ws).trans hq

end QromOT.BatchOT.Grouped.Lattice.Certified

namespace QromOT.BatchOT.Grouped.Lattice.FourWay
open Cslib Cslib.Crypto.Protocols.UC
/-- The concrete setup port pays for every programmed cell. -/
theorem setupPort_write {Sid : Type} [Global.Session Sid] (k : ℕ) (c)
    (ws : Cslib.Crypto.Protocols.UC.ProgrammableRO.Writes (shape k).Value) :
    ws.length ≤ ((setupPort (Sid := Sid)).words.request k (c, .program ws)).length := by
  rw [setupPort_request_program, List.length_append,
    Turing.MultiTapeTM.length_encList_of_forall (setupEntry k) ws (fun x _ => setupEntry_length k x)]
  calc ws.length = ws.length * 1 := (Nat.mul_one _).symm
    _ ≤ ws.length * (2 * _ + 1) := Nat.mul_le_mul_left _ (by omega)
    _ ≤ _ := Nat.le_add_left _ _
end QromOT.BatchOT.Grouped.Lattice.FourWay

namespace QromOT.BatchOT.Grouped.Lattice.FourWay
open Cslib Cslib.Quantum Cslib.Crypto Cslib.Crypto.Protocols.UC Cslib.Crypto.Protocols.UC.Quantum
open Cslib.Crypto.Protocols.UC.Quantum.Computational
open QromOT.BatchOTq QromOT.BatchOT.Grouped.Shape QromOT.BatchOT.Grouped.Shape.Encoding
open FS.Growing FS.Growing.Regev Certified
open scoped Classical

variable {Sid : Type} [Global.Session Sid] [DecidableEq Sid] (sid : Sid)
variable {AQ AR : ℕ → Type} {LA : (k : ℕ) → ℕ → AQ k → Type}
  (external : Presentation (fun k => LA k k) (fun k => netSpec (AQ k) (AR k)))

open DepWordInterface Computational.Global in
/-- A3-B at the concrete ports: all three budgets of the joint caller, from eligibility alone. -/
theorem joint_budget {cap : ℕ → ℕ} (hcap : PolynomiallyBounded cap)
    (control : ∀ k q r, (external.words.reply k q r).length ≤ cap k)
    (A : Computational.Global.Adversary (deployment encoding sid setupPort)
      (boundary (LA := LA) external partyPort) realNetwork)
    (hA : (source encoding sid setupPort (LA := LA) external partyPort rawReal routedReal).Eligible A)
    (C : Finset (Fin 2))
    (Z : Computational.Global.Tester (deployment encoding sid setupPort)
      (boundary (LA := LA) external partyPort) C)
    (hZ : (source encoding sid setupPort (LA := LA) external partyPort rawReal routedReal).Tests A C Z)
    (z : ℕ → List Bool) (hz : PolynomiallyBounded fun k => (z k).length) :
    ∃ a : QuantumAdvice, (fixedCaller A Z z).IsQPTWithAdvice
        (imports (source encoding sid setupPort (LA := LA) external partyPort rawReal routedReal))
        (lendSum (lendSum partyPort.lend
          (realRouted (LA := LA) external partyPort rawReal routedReal).lend) setupPort.lend)
        a.interleave ∧
      ∃ T : ℕ → ℕ, PolynomiallyBounded T ∧ ∀ k,
        OracleComp.IsCostBounded ((encoding (Sid := Sid) k).count _)
          (Global.AuthenticatedAbsorb.joint (A k) C (Z k) k (z k)) (T k) ∧
        OracleComp.IsCostBounded (portCost (fun _ => 1))
          (Global.AuthenticatedAbsorb.joint (A k) C (Z k) k (z k)) (T k) ∧
        OracleComp.IsCostBounded (portCost Direct.writePrice)
          (Global.AuthenticatedAbsorb.joint (A k) C (Z k) k (z k)) (T k * T k) ∧
        (encoding (Sid := Sid) k).allowed sid C
          (Global.AuthenticatedAbsorb.joint (A k) C (Z k) k (z k)) := by
  obtain ⟨a, ha, T, hT, h⟩ := caller_budget_write encoding sid setupPort external partyPort rawReal
    routedReal Wire.party_norm setup_norm Wire.party_card setup_card (commonCap_poly hcap)
    (exports_fit sid external control) (imports_fit sid external) (fun k c ws => setupPort_write k c ws)
    A hA C Z hZ z hz
  exact ⟨a, ha, T, hT, fun k => ⟨(h k).1, (h k).2.1, (h k).2.2, joint_allowed (encoding (Sid := Sid) k) sid C (A k) (Z k) k (z k)⟩⟩

/-- Restated X4 leaf (concrete instance, reply cap of the control interface). -/
theorem sender_slot_reducesC {cap : ℕ → ℕ} (hcap : PolynomiallyBounded cap)
    (control : ∀ k q r, (external.words.reply k q r).length ≤ cap k)
    (A : Computational.Global.Adversary (deployment encoding sid setupPort)
      (boundary (LA := LA) external partyPort) realNetwork)
    (hA : (source encoding sid setupPort (LA := LA) external partyPort rawReal routedReal).Eligible A)
    (Z : Computational.Global.Tester (deployment encoding sid setupPort)
      (boundary (LA := LA) external partyPort) {0})
    (hZ : (source encoding sid setupPort (LA := LA) external partyPort rawReal routedReal).Tests A {0} Z)
    (z : ℕ → List Bool) (hz : PolynomiallyBounded fun k => (z k).length)
    (a : ∀ k, (shape k).A) (B : ∀ k, Finset (shape k).A) (c : ∀ k, Context k) :
    Reduces (fun k =>
      let ctx := Global.AuthenticatedAbsorb.joint (A k) {0} (Z k)
      wordTest k (Switch.test (key k)
        ((encoding (Sid := Sid) k).senderView sid (enc k) (key k) (ctx k (z k)) (ctx.init k (z k))
          ((shape k).bits.symm 0)) (B k) (a k)) (c k)) := sorry

/-- Restated X5 leaf. -/
theorem honest_slot_reducesC {cap : ℕ → ℕ} (hcap : PolynomiallyBounded cap)
    (control : ∀ k q r, (external.words.reply k q r).length ≤ cap k)
    (A : Computational.Global.Adversary (deployment encoding sid setupPort)
      (boundary (LA := LA) external partyPort) realNetwork)
    (hA : (source encoding sid setupPort (LA := LA) external partyPort rawReal routedReal).Eligible A)
    (Z : Computational.Global.Tester (deployment encoding sid setupPort)
      (boundary (LA := LA) external partyPort) ∅)
    (hZ : (source encoding sid setupPort (LA := LA) external partyPort rawReal routedReal).Tests A ∅ Z)
    (z : ℕ → List Bool) (hz : PolynomiallyBounded fun k => (z k).length)
    (fake : Bool) (c : ∀ k, Context k) :
    Reduces (fun k =>
      let ctx := Global.AuthenticatedAbsorb.joint (A k) ∅ (Z k)
      wordTest k (honestTest k (encoding (Sid := Sid) k) sid (ctx k (z k)) (ctx.init k (z k)) fake)
        (c k)) := sorry
end QromOT.BatchOT.Grouped.Lattice.FourWay
#print axioms QromOT.BatchOT.Grouped.Lattice.FourWay.joint_budget
