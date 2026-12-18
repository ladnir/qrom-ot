import QromOT.Grouped.Certified.Budget
import QromOT.Grouped.Certified.Lowered
import QromOT.Grouped.Certified.Reduces

/-! # Analytic assembly: `close_of_tests` and `emulates_of_tests`

`close_of_tests` is about `real`/`simulator` (it rests on `run_bound`). `close_of_testsL` and
`emulates_of_testsL` transfer it to the elementary family `realL` and simulator `simulatorL`
through the execution-law equalities `run_realL` and `run_simulatorL`. -/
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


open Filter in
/-- Analytic assembly with the dependent control interface and the weaker test predicate. -/
theorem close_of_tests
    (hard : QuantumAdviceDecisionLWE n samples width gaussianNoise)
    (A : Computational.Global.Adversary (deployment E sid port)
      (boundary (LA := LA) external party) realNetwork) (C : Finset (Fin 2))
    (Z : Computational.Global.Tester (deployment E sid port) (boundary (LA := LA) external party) C)
    (z : ℕ → List Bool) (q : ℕ → ℕ) (hq : PolynomiallyBounded q)
    (hb : ∀ k, OracleComp.IsCostBounded ((E k).count _)
      (Global.AuthenticatedAbsorb.joint (A k) C (Z k) k (z k)) (q k))
    (ht : ∀ i : Fin 3, Reduces (fun k =>
      wordTest k (slotTest (tests E sid port external party A C Z z) i k)
        (context k (slotTest (tests E sid port external party A C Z z) i k)))) :
    Negligible (fun k => Game.advantage
      (Computational.Global.run (setup E sid port) (real E sid port (LA := LA) external party) A C Z k (z k))
      (Computational.Global.run (setup E sid port) (ideal E sid port (LA := LA) external party)
        (simulator E sid port external party A) C Z k (z k))) := by
  let L := tests E sid port external party A C Z z
  have hlen : ∀ k, (L k).length ≤ 3 := by
    intro k
    change (keyTests k (E k) sid _ _ C).length ≤ 3
    unfold keyTests
    split
    · simp
    · split
      · exact (senderTests_length _ _ _ _ _).le
      · simp
  have hslot (i : Fin 3) : Small (fun k => charge k (slotTest L i k)) :=
    charge_negligible' hard (slotTest L i) (ht i)
  have three : ∀ k, ((L k).map (charge k)).sum ≤
      (charge k (slotTest L 0 k) + charge k (slotTest L 1 k)) + charge k (slotTest L 2 k) := by
    intro k
    have h0 : 0 ≤ charge k (fun _ => PMF.pure false) := by unfold charge; positivity
    have hl := hlen k
    unfold slotTest
    match hL : L k with
    | [] => simp; linarith
    | [x] => simp; linarith
    | [x,y] => simp; linarith
    | [x,y,w] => simp [add_assoc]
    | _ :: _ :: _ :: _ :: _ => rw [hL] at hl; simp at hl; omega
  have hsum : Small (fun k => ((L k).map (charge k)).sum) :=
    ((Small.add (hslot 0) (hslot 1)).add (hslot 2)).mono three
  have h := hsum.add (residual_small (fun _ => C) hq)
  refine negligible_of_eventually_le h ?_
  filter_upwards [eventually_ge_atTop 2] with k hk
  have hr := run_bound E sid port external party A C Z z k hk (q k) (hb k)
  rw [← NNReal.coe_le_coe, Game.coe_advantage, Game.coe_succProbability, Game.coe_succProbability]
  exact hr.trans (Real.le_coe_toNNReal _) |>.trans (le_of_eq rfl)

open DepWordInterface Computational.Global in
/-- Conditional assembly: everything except the honest certificate, the controller
certificate, the port obligations and the test implementations is discharged here. -/
theorem emulates_of_tests
    (hard : QuantumAdviceDecisionLWE n samples width gaussianNoise)
    (normP : party.words.UniformNormalization) (normG : port.words.UniformNormalization)
    (cardP : HasLendCard 2 party.words party.card) (cardG : HasLendCard 2 port.words port.card)
    {cap : ℕ → ℕ} (hcap : PolynomiallyBounded cap)
    (fits : ∀ k q r, ((exports (deployment E sid port)
      (boundary (LA := LA) external party)).reply k q r).length ≤ cap k)
    (fitsI : ∀ k q r, ((imports (source E sid port (LA := LA) external party raw rwords)).reply k q r).length ≤ cap k)
    (s : DepQPTCertificate (fun k C => (Quantum.GlobalPort.routeAccess
        ((E k).controller sid (enc k) (key k))) k C)
      ((idealRouted (LA := LA) external party iraw iwords).words.sum port.words)
      (realRouted (LA := LA) external party raw rwords).words
      (lendSum (idealRouted (LA := LA) external party iraw iwords).lend port.lend)
      (realRouted (LA := LA) external party raw rwords).lend)
    (cardCost : ComputableInPolyTime
      (fun x : PPTParam 2 × (port.words.Channel × List Bool) =>
        port.card x.1.secParam (port.words.decodeQuery x.1.secParam x.2.1 x.2.2))
      (encProd (encPPTParam 2) (encProd (encFinite port.words.Channel) encBits)) encUnary)
    (capP : Polynomial ℕ)
    (fitsP : ∀ k q r, (((realRouted (LA := LA) external party raw rwords).words.sum port.words).reply k q r).length ≤ capP.eval k)
    (size : PPTParam 2 → ℕ)
    (hsize : PolyBounded (fun p => (encPPTParam 2 p).length) size)
    (bounded : ∀ (p : PPTParam 2) (st : ((Quantum.GlobalPort.routeAccess
        ((E p.secParam).controller sid (enc p.secParam) (key p.secParam))) p.secParam p.corrupted).State),
      ((s.codec p.secParam p.corrupted).enc st).length ≤ size p)
    (testsOK : ∀ A, (source E sid port (LA := LA) external party raw rwords).Eligible A →
      ∀ (C : Finset (Fin 2))
        (Z : Computational.Global.Tester (deployment E sid port) (boundary (LA := LA) external party) C),
        (source E sid port (LA := LA) external party raw rwords).Tests A C Z →
      ∀ z : ℕ → List Bool, PolynomiallyBounded (fun k => (z k).length) →
      ∀ i : Fin 3, Reduces (fun k =>
        wordTest k (slotTest (tests E sid port external party A C Z z) i k)
          (context k (slotTest (tests E sid port external party A C Z z) i k)))) :
    Computational.Global.EmulatesOn (setup E sid port)
      (source E sid port (LA := LA) external party raw rwords)
      (target E sid port (LA := LA) external party iraw iwords)
      (real E sid port (LA := LA) external party) (ideal E sid port (LA := LA) external party) := by
  intro A hA
  refine ⟨simulator E sid port external party A,
    simulator_eligible E sid port external party raw iraw rwords iwords A hA s normG cardCost capP fitsP
      size hsize bounded,
    carry E sid port external party raw iraw rwords iwords A, ?_⟩
  intro C Z hZ z hz
  obtain ⟨a,ha,T,hT,hb⟩ := caller_budget E sid port external party raw rwords normP normG cardP cardG
    hcap fits fitsI A hA C Z hZ z hz
  exact close_of_tests E sid port external party hard A C Z z T hT (fun k => (hb k).1)
    (testsOK A hA C Z hZ z hz)

/-! ## The elementary family -/

/-- `close_of_tests` for the elementary family `realL` and simulator `simulatorL`. -/
theorem close_of_testsL
    (hard : QuantumAdviceDecisionLWE n samples width gaussianNoise)
    (A : Computational.Global.Adversary (deployment E sid port)
      (boundary (LA := LA) external party) realNetwork) (C : Finset (Fin 2))
    (Z : Computational.Global.Tester (deployment E sid port) (boundary (LA := LA) external party) C)
    (z : ℕ → List Bool) (q : ℕ → ℕ) (hq : PolynomiallyBounded q)
    (hb : ∀ k, OracleComp.IsCostBounded ((E k).count _)
      (Global.AuthenticatedAbsorb.joint (A k) C (Z k) k (z k)) (q k))
    (ht : ∀ i : Fin 3, Reduces (fun k =>
      wordTest k (slotTest (tests E sid port external party A C Z z) i k)
        (context k (slotTest (tests E sid port external party A C Z z) i k)))) :
    Negligible (fun k => Game.advantage
      (Computational.Global.run (setup E sid port) (realL E sid port (LA := LA) external party)
        A C Z k (z k))
      (Computational.Global.run (setup E sid port) (ideal E sid port (LA := LA) external party)
        (simulatorL E sid port external party A) C Z k (z k))) := by
  simp only [run_realL, run_simulatorL]
  exact close_of_tests E sid port external party hard A C Z z q hq hb ht

open DepWordInterface Computational.Global in
/-- `emulates_of_tests` for the elementary family `realL`, with the controller certificate for
the elementary controller `controllerL`. -/
theorem emulates_of_testsL
    (hard : QuantumAdviceDecisionLWE n samples width gaussianNoise)
    (normP : party.words.UniformNormalization) (normG : port.words.UniformNormalization)
    (cardP : HasLendCard 2 party.words party.card) (cardG : HasLendCard 2 port.words port.card)
    {cap : ℕ → ℕ} (hcap : PolynomiallyBounded cap)
    (fits : ∀ k q r, ((exports (deployment E sid port)
      (boundary (LA := LA) external party)).reply k q r).length ≤ cap k)
    (fitsI : ∀ k q r, ((imports (source E sid port (LA := LA) external party raw rwords)).reply k q r).length ≤ cap k)
    (s : ControllerCertL E sid port external party raw iraw rwords iwords)
    (cardCost : ComputableInPolyTime
      (fun x : PPTParam 2 × (port.words.Channel × List Bool) =>
        port.card x.1.secParam (port.words.decodeQuery x.1.secParam x.2.1 x.2.2))
      (encProd (encPPTParam 2) (encProd (encFinite port.words.Channel) encBits)) encUnary)
    (capP : Polynomial ℕ)
    (fitsP : ∀ k q r, (((realRouted (LA := LA) external party raw rwords).words.sum port.words).reply k q r).length ≤ capP.eval k)
    (size : PPTParam 2 → ℕ)
    (hsize : PolyBounded (fun p => (encPPTParam 2 p).length) size)
    (bounded : ∀ (p : PPTParam 2) (st : ((Quantum.GlobalPort.routeAccess
        (controllerL E sid p.secParam)) p.secParam p.corrupted).State),
      ((s.codec p.secParam p.corrupted).enc st).length ≤ size p)
    (testsOK : ∀ A, (source E sid port (LA := LA) external party raw rwords).Eligible A →
      ∀ (C : Finset (Fin 2))
        (Z : Computational.Global.Tester (deployment E sid port) (boundary (LA := LA) external party) C),
        (source E sid port (LA := LA) external party raw rwords).Tests A C Z →
      ∀ z : ℕ → List Bool, PolynomiallyBounded (fun k => (z k).length) →
      ∀ i : Fin 3, Reduces (fun k =>
        wordTest k (slotTest (tests E sid port external party A C Z z) i k)
          (context k (slotTest (tests E sid port external party A C Z z) i k)))) :
    Computational.Global.EmulatesOn (setup E sid port)
      (source E sid port (LA := LA) external party raw rwords)
      (target E sid port (LA := LA) external party iraw iwords)
      (realL E sid port (LA := LA) external party) (ideal E sid port (LA := LA) external party) := by
  intro A hA
  refine ⟨simulatorL E sid port external party A,
    simulatorL_eligible E sid port external party raw iraw rwords iwords A hA s normG cardCost capP
      fitsP size hsize bounded,
    carryL E sid port external party raw iraw rwords iwords A, ?_⟩
  intro C Z hZ z hz
  obtain ⟨a,ha,T,hT,hb⟩ := caller_budget E sid port external party raw rwords normP normG cardP cardG
    hcap fits fitsI A hA C Z hZ z hz
  exact close_of_testsL E sid port external party hard A C Z z T hT (fun k => (hb k).1)
    (testsOK A hA C Z hZ z hz)

/-! ## Leaf interfaces for the test implementations (statements only) -/

end QromOT.BatchOT.Grouped.Lattice.Certified
