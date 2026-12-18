import QromOT.Grouped.Certified.Family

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
  (iwords : DepWordInterface (fun k => netSpec
    (RoutedNetQ 2 (BatchInput (batch k)) (Sim.Back (shape k)))
    (RoutedNetR (OTOutput (batch k).Output) Sim.Reply)))


open DepWordInterface in
/-- W2-M: simulator eligibility from a controller certificate (generic attachment). -/
theorem simulator_eligible
    (A : Computational.Global.Adversary (deployment E sid port)
      (boundary (LA := LA) external party) realNetwork)
    (hA : (source E sid port (LA := LA) external party raw rwords).Eligible A)
    (s : DepQPTCertificate (fun k C => (Quantum.GlobalPort.routeAccess
        ((E k).controller sid (enc k) (key k))) k C)
      ((idealRouted (LA := LA) external party iraw iwords).words.sum port.words)
      (realRouted (LA := LA) external party raw rwords).words
      (lendSum (idealRouted (LA := LA) external party iraw iwords).lend port.lend)
      (realRouted (LA := LA) external party raw rwords).lend)
    (norm : port.words.UniformNormalization)
    (cardCost : ComputableInPolyTime
      (fun x : PPTParam 2 × (port.words.Channel × List Bool) =>
        port.card x.1.secParam (port.words.decodeQuery x.1.secParam x.2.1 x.2.2))
      (encProd (encPPTParam 2) (encProd (encFinite port.words.Channel) encBits)) encUnary)
    (cap : Polynomial ℕ)
    (fits : ∀ k q r, (((realRouted (LA := LA) external party raw rwords).words.sum port.words).reply k q r).length ≤ cap.eval k)
    (size : PPTParam 2 → ℕ)
    (hsize : PolyBounded (fun p => (encPPTParam 2 p).length) size)
    (bounded : ∀ (p : PPTParam 2) (st : ((Quantum.GlobalPort.routeAccess
        ((E p.secParam).controller sid (enc p.secParam) (key p.secParam))) p.secParam p.corrupted).State),
      ((s.codec p.secParam p.corrupted).enc st).length ≤ size p) :
    (target E sid port (LA := LA) external party iraw iwords).Eligible
      (simulator E sid port external party A) := by
  obtain ⟨⟨a⟩,-⟩ := hA
  exact ⟨⟨QromOT.BatchOT.Global.CertifiedGlobalComp.certificate (d := deployment E sid port) (N := realNetwork) (M := idealNetwork) A
    (fun k => (E k).controller sid (enc k) (key k))
    (realRouted (LA := LA) external party raw rwords)
    (idealRouted (LA := LA) external party iraw iwords) a s norm cardCost cap fits size hsize bounded⟩, trivial⟩

theorem carry (A) (C : Finset (Fin 2))
    (Z : Computational.Global.Tester (deployment E sid port) (boundary (LA := LA) external party) C)
    (h : (source E sid port (LA := LA) external party raw rwords).Tests A C Z) :
    (target E sid port (LA := LA) external party iraw iwords).Tests
      (simulator E sid port external party A) C Z := ⟨h.1, trivial⟩

open DepWordInterface Computational.Global in
/-- W1-H: budgets of the linked caller. -/
theorem caller_budget
    (normP : party.words.UniformNormalization) (normG : port.words.UniformNormalization)
    (cardP : HasLendCard 2 party.words party.card) (cardG : HasLendCard 2 port.words port.card)
    {cap : ℕ → ℕ} (hcap : PolynomiallyBounded cap)
    (fits : ∀ k q r, ((exports (deployment E sid port)
      (boundary (LA := LA) external party)).reply k q r).length ≤ cap k)
    (fitsI : ∀ k q r, ((imports (source E sid port (LA := LA) external party raw rwords)).reply k q r).length ≤ cap k)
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
          (Global.AuthenticatedAbsorb.joint (A k) C (Z k) k (z k)) (T k) := by
  have hlift : liftQPT (source E sid port (LA := LA) external party raw rwords) A :=
    QromOT.BatchOT.Global.CertifiedGlobalLift.isDepQPTFamily hA.1 normP normG cardP cardG
  obtain ⟨b,hb⟩ := hcap.exists_polynomial_le
  obtain ⟨a,ha⟩ := hZ.advised_absorption hlift z
    (cap_of_reply_polynomial A Z _ b (fun k q r => (fits k q r).trans (hb k).2))
  refine ⟨a,ha,?_⟩
  obtain ⟨T,hT,h⟩ := port_budget_of_advice ha hcap fitsI z hz
  refine ⟨T,hT,fun k => ⟨?_,?_⟩⟩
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

end QromOT.BatchOT.Grouped.Lattice.Certified
