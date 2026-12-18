import QromOT
set_option pp.proofs false
set_option maxHeartbeats 0
open Cslib Cslib.Quantum Cslib.Crypto Cslib.Crypto.Protocols.UC Cslib.Crypto.Protocols.UC.Quantum
open Cslib.Crypto.Protocols.UC.Quantum.Computational
open QromOT.BatchOT QromOT.BatchOT.Global QromOT.BatchOT.FS.Growing
open QromOT.BatchOT.Grouped.Lattice QromOT.BatchOT.Grouped.Lattice.Certified QromOT.BatchOT.Grouped.Lattice.FourWay

-- 1. same parameters in the hypothesis, by full names
set_option pp.fullNames true in
#check @QromOT.regev_realizes_ot
set_option pp.fullNames true in
#check @QromOT.regev_realizes_four_way_ot

-- hypotheses are literally the same Prop
example : (QuantumAdviceDecisionLWE QromOT.BatchOT.FS.Growing.n QromOT.BatchOT.FS.Growing.samples
    QromOT.BatchOT.FS.Growing.width QromOT.BatchOT.FS.Growing.Regev.gaussianNoise) =
  (QuantumAdviceDecisionLWE n samples width Regev.gaussianNoise) := rfl

-- 2. the binary theorem derives from, and the 4-way one has, the same shape: test by unification
section
variable {Sid : Type} [Session Sid] [DecidableEq Sid] (sid : Sid)
  (hard : QuantumAdviceDecisionLWE n samples width Regev.gaussianNoise)
-- unfold EmulatesOn explicitly: simulator before C, Z, z
example : ∀ A, (source encoding sid setupPort (LA := RegevInstance.ControlLend) RegevInstance.control partyPort rawReal routedReal).Eligible A →
    ∃ S, (target encoding sid setupPort (LA := RegevInstance.ControlLend) RegevInstance.control partyPort rawIdeal routedIdeal).Eligible S ∧
      (∀ C Z, (source encoding sid setupPort (LA := RegevInstance.ControlLend) RegevInstance.control partyPort rawReal routedReal).Tests A C Z →
        (target encoding sid setupPort (LA := RegevInstance.ControlLend) RegevInstance.control partyPort rawIdeal routedIdeal).Tests S C Z) ∧
      (∀ C Z, (source encoding sid setupPort (LA := RegevInstance.ControlLend) RegevInstance.control partyPort rawReal routedReal).Tests A C Z →
        AdviceClose
          (Computational.Global.run (setup encoding sid setupPort) (realL encoding sid setupPort (LA := RegevInstance.ControlLend) RegevInstance.control partyPort) A C Z)
          (Computational.Global.run (setup encoding sid setupPort) (ideal encoding sid setupPort (LA := RegevInstance.ControlLend) RegevInstance.control partyPort) S C Z)) := by
  intro A hA
  obtain ⟨S, h⟩ := (QromOT.regev_realizes_four_way_ot sid hard).2 A hA
  exact ⟨S, h.eligible, h.carry, h.close⟩

-- and the same statement about the ORIGINAL real family, via run_realL
example : ∀ A, (source encoding sid setupPort (LA := RegevInstance.ControlLend) RegevInstance.control partyPort rawReal routedReal).Eligible A →
    ∃ S, (target encoding sid setupPort (LA := RegevInstance.ControlLend) RegevInstance.control partyPort rawIdeal routedIdeal).Eligible S ∧
      (∀ C Z, (source encoding sid setupPort (LA := RegevInstance.ControlLend) RegevInstance.control partyPort rawReal routedReal).Tests A C Z →
        (target encoding sid setupPort (LA := RegevInstance.ControlLend) RegevInstance.control partyPort rawIdeal routedIdeal).Tests S C Z) ∧
      (∀ C Z, (source encoding sid setupPort (LA := RegevInstance.ControlLend) RegevInstance.control partyPort rawReal routedReal).Tests A C Z →
        AdviceClose
          (Computational.Global.run (setup encoding sid setupPort) (real encoding sid setupPort (LA := RegevInstance.ControlLend) RegevInstance.control partyPort) A C Z)
          (Computational.Global.run (setup encoding sid setupPort) (ideal encoding sid setupPort (LA := RegevInstance.ControlLend) RegevInstance.control partyPort) S C Z)) := by
  intro A hA
  obtain ⟨S, h⟩ := (QromOT.regev_realizes_four_way_ot sid hard).2 A hA
  refine ⟨S, h.eligible, h.carry, fun C Z hZ => ?_⟩
  have hc := h.close C Z hZ
  have e : Computational.Global.run (setup encoding sid setupPort) (real encoding sid setupPort (LA := RegevInstance.ControlLend) RegevInstance.control partyPort) A C Z
      = Computational.Global.run (setup encoding sid setupPort) (realL encoding sid setupPort (LA := RegevInstance.ControlLend) RegevInstance.control partyPort) A C Z := by
    funext k z; exact (run_realL encoding sid setupPort RegevInstance.control partyPort A C Z k z).symm
  rw [e]; exact hc

-- EmulatesOn for the ORIGINAL family `real` (Family-level statement)
example : Computational.Global.EmulatesOn (setup encoding sid setupPort)
      (source encoding sid setupPort (LA := RegevInstance.ControlLend) RegevInstance.control partyPort rawReal routedReal)
      (target encoding sid setupPort (LA := RegevInstance.ControlLend) RegevInstance.control partyPort rawIdeal routedIdeal)
      (real encoding sid setupPort (LA := RegevInstance.ControlLend) RegevInstance.control partyPort)
      (ideal encoding sid setupPort (LA := RegevInstance.ControlLend) RegevInstance.control partyPort) := by
  intro A hA
  obtain ⟨S, h⟩ := (QromOT.regev_realizes_four_way_ot sid hard).2 A hA
  refine ⟨S, h.eligible, h.carry, fun C Z hZ => ?_⟩
  have e : Computational.Global.run (setup encoding sid setupPort) (real encoding sid setupPort (LA := RegevInstance.ControlLend) RegevInstance.control partyPort) A C Z
      = Computational.Global.run (setup encoding sid setupPort) (realL encoding sid setupPort (LA := RegevInstance.ControlLend) RegevInstance.control partyPort) A C Z := by
    funext k z; exact (run_realL encoding sid setupPort RegevInstance.control partyPort A C Z k z).symm
  rw [e]; exact h.close C Z hZ

-- realL is definitionally lowerProtocol of the base protocol, at the handoff's samplers
example (k : ℕ) : (realL encoding sid setupPort (LA := RegevInstance.ControlLend) RegevInstance.control partyPort).protocol k
   = CertifiedRealExec.lowerProtocol ((encoding k).real sid (enc k) (key k)) := rfl
example (k : ℕ) : (ideal encoding sid setupPort (LA := RegevInstance.ControlLend) RegevInstance.control partyPort).protocol k
   = (encoding (Sid := Sid) k).ideal sid := rfl
example (k : ℕ) : setup encoding sid setupPort k = (encoding (Sid := Sid) k).setup := rfl
-- binary and four-way use the same control boundary presentation
example : (boundary (LA := RegevInstance.ControlLend) RegevInstance.control partyPort).control = RegevInstance.control := rfl
example : (CertifiedProfile.boundary (LA := RegevInstance.ControlLend) RegevSample.F RegevSample.D RegevInstance.control).control = RegevInstance.control := rfl
end

#print AdviceClose
#print Game.WithClassicalAdvice
#print QuantumAdviceIndistinguishable
#print Computational.Global.Witness
#print QromOT.BatchOT.Global.Session
#print QromOT.BatchOT.Grouped.Shape.four
#print QromOT.BatchOT.Grouped.Shape.Encoding.functionality
#print QromOT.BatchOT.Grouped.Lattice.FourWay.HonestMachine
#print QromOT.BatchOT.Grouped.Lattice.FourWay.HonestMachineAt
#print QromOT.BatchOT.Grouped.Lattice.FourWay.SenderWords
#print QromOT.BatchOT.Grouped.Lattice.FourWay.HonestWords
#print axioms emulates_of_testsL
#print axioms sender_slot_reducesC
#print axioms honest_slot_reducesC
#print axioms Reduces.of_mixture
#print axioms charge_negligible'
#print axioms QromOT.BatchOT.Grouped.Lattice.gaussian_reduction
#print axioms QromOT.BatchOT.Grouped.Lattice.gaussian_execution
#print axioms QromOT.BatchOT.Grouped.Shape.Encoding.four_reduction
#check @QromOT.BatchOT.Grouped.Lattice.gaussian_reduction
#check @QromOT.BatchOT.Grouped.Lattice.gaussian_execution
#check @QromOT.BatchOT.Grouped.Shape.Encoding.four_reduction
#check @exports_fit
#check @imports_fit
#check @routed_fit
#check @setup_norm
#check @Wire.party_norm
