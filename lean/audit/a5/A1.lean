import QromOT
set_option pp.proofs false
set_option maxHeartbeats 0
open Cslib Cslib.Quantum Cslib.Crypto Cslib.Crypto.Protocols.UC Cslib.Crypto.Protocols.UC.Quantum
open Cslib.Crypto.Protocols.UC.Quantum.Computational
open QromOT.BatchOT QromOT.BatchOT.Global QromOT.BatchOT.FS.Growing
open QromOT.BatchOT.Grouped.Lattice QromOT.BatchOT.Grouped.Lattice.Certified QromOT.BatchOT.Grouped.Lattice.FourWay

#check @QromOT.regev_realizes_ot
#check @QromOT.regev_realizes_four_way_ot
#check @gaussian_global_four_way_ot
#check @RegevInstance.gaussian_global_ot
#print axioms QromOT.regev_realizes_ot
#print axioms QromOT.regev_realizes_four_way_ot
#print axioms gaussian_global_four_way_ot
#print axioms honest_certificateL
#print axioms controller_certificateL
#print axioms controller_boundedL
#print axioms sender_machine
#print axioms honest_machine
#print axioms run_realL
#print axioms run_simulatorL
#print axioms slots_reduce
#check @honest_certificateL
#check @controller_certificateL
#check @controller_boundedL
#check @sender_machine
#check @honest_machine
#check @sender_slot_reducesC
#check @honest_slot_reducesC
#check @run_realL
#check @run_simulatorL
#check @slots_reduce
#check @emulates_of_testsL
#print Computational.Global.EmulatesOn
#print DepQPTCertificate
#print QuantumAdviceDecisionLWE
#print QromOT.BatchOT.Grouped.Lattice.Certified.setup
#print QromOT.BatchOT.Grouped.Lattice.Certified.source
#print QromOT.BatchOT.Grouped.Lattice.Certified.target
#print QromOT.BatchOT.Grouped.Lattice.Certified.realL
#print QromOT.BatchOT.Grouped.Lattice.Certified.ideal
#print QromOT.BatchOT.Grouped.Lattice.Certified.Reduces
#print QromOT.BatchOT.Grouped.Lattice.FourWay.encoding
#print QromOT.BatchOT.Grouped.Lattice.FourWay.setupPort
#print QromOT.BatchOT.Grouped.Lattice.FourWay.partyPort
#print QromOT.BatchOT.Grouped.Lattice.FourWay.rawReal
#print QromOT.BatchOT.Grouped.Lattice.FourWay.routedReal
#print QromOT.BatchOT.Grouped.Lattice.FourWay.rawIdeal
#print QromOT.BatchOT.Grouped.Lattice.FourWay.routedIdeal
#print RegevInstance.source
#print RegevInstance.target
#print RegevInstance.ideal
#print RegevInstance.explicitReal
#print QromOT.BatchOT.Grouped.Lattice.shape
#print QromOT.BatchOT.Grouped.Shape
#print QromOT.BatchOT.Grouped.Shape.Encoding
example : @QromOT.BatchOT.Grouped.Lattice.gaussianNoise = @Regev.gaussianNoise := rfl
