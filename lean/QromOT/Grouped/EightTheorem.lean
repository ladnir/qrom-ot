import QromOT.Grouped.EightSecurity
import QromOT.Grouped.EightInhabited

/-! # The eight-way one-head OT reduction

This result is about the actual authenticated global executions for the two
fixed schedules. It exposes the cost of decoding and the gaps of explicit
lattice tests. It does not assume an efficient adversary merely because
the number of its oracle queries is bounded. -/

noncomputable section
namespace QromOT.BatchOT.Grouped.Eight
open Suite.Encoding Schedule
open QromOT.BatchOT.Grouped.Eight.Ring
open scoped Classical
set_option synthInstance.maxSize 3500
set_option maxHeartbeats 1000000

variable {Sid : Type} [Fintype Sid] [DecidableEq Sid]

def coinOrder : ZMod (Fintype.card Coins) ≃ Coins :=
  Fintype.equivOfCardEq (ZMod.card _)

/-- For every real adversary there is one simulator for all corruption
sets, environments and input words. The bound counts the adversary's and
environment's joint oracle queries. -/
theorem one_head_ot (p : Parameters) (E : p.protocol.Encoding Sid)
    (sid : Sid) (e : ZMod (Fintype.card Coins) ≃ Coins) :
    Reduction (S := p.params) E sid e :=
  global_reduction (S := p.params) E sid e p.outputSpec p.checkSpec p.schedule

theorem one_head_128 (E : small.protocol.Encoding Sid) (sid : Sid) :
    Reduction (S := small.params) E sid coinOrder := one_head_ot small E sid coinOrder

theorem one_head_256 (E : large.protocol.Encoding Sid) (sid : Sid) :
    Reduction (S := large.params) E sid coinOrder := one_head_ot large E sid coinOrder

end QromOT.BatchOT.Grouped.Eight
