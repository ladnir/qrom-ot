import EchoOT.BatchOT.Global.M6HonestQPTSparse
import EchoOT.BatchOT.Global.PassiveRuntime

/-! # Sparse packet and tag lookup in the passive simulator activation -/

noncomputable section
set_option backward.isDefEq.respectTransparency false
namespace EchoOT.BatchOT.Global.M6SimQPT

open Cslib Cslib.Probability
open EchoOT.BatchOT EchoOT.BatchOTq Compact Receiver.Rows
open ReceiverHonestProgram
open M6HonestQPTSparse

variable {P : Params} [Nonempty P.Seed]

def passiveViewSource (H : RowHiding P) (c : PassiveCoins H) (dflt : P.Table) :
    Code P (Compact.PassiveView P) := do
  let f := firstFlight c.n
  let t ← cellsSparse dflt (readOrder (packetReads f)) []
  let u ← cellsSparse dflt (readOrder (packetReads₂ f (table dflt t))) t
  let l := PassiveView.packet H c (table dflt u)
  let h ← binding l
  let k ← first f
  let y ← get .challenge (code (FS.Digests P) (k,h))
  let ρ := (decode P.Seed y).getD (Classical.choice ‹Nonempty P.Seed›)
  let ts ← cellsSparse dflt (readOrder (zeroTagReads c.sc.η ρ)) []
  let tg := passiveTags (table dflt ts) c.sc.η ρ c.W
  return ⟨f,l,h,ρ,tg,c.ab,c.sc.ζ⟩

/-- The first schedule command computes exactly the sparse transcript,
including binding and challenge evaluations in their original order. -/
theorem passive_view_source (H : RowHiding P) (c : PassiveCoins H) (dflt : P.Table) :
    PassiveView.readView H c dflt = passiveViewSource H c dflt := by
  unfold PassiveView.readView passiveViewSource
  simp only [staged_eq,bind_assoc,pure_bind]
  apply bind_congr
  intro t
  apply bind_congr
  intro u
  apply bind_congr
  intro h
  apply bind_congr
  intro k
  apply bind_congr
  intro y
  simp [readOrder,cellsSparse]

variable [Nonempty P.Table]

def passiveScheduleSource (H : RowHiding P) (q : ReceiverRuntime.Schedule P) (mem : PassiveRuntime.Memory H) :
    ProbOracleComp (PassiveRuntime.Actions P) (Option (FS.Message P) × PassiveRuntime.Memory H) := do
  let s : PassiveRuntime.Active P ← match mem with
    | .fresh c => do
      let v ← ProbOracleComp.simulate PassiveRuntime.viewAction
        (passiveViewSource H c (Classical.choice ‹Nonempty P.Table›))
      pure {v := v}
    | .active s => pure s
  let (y,t) ← PassiveRuntime.advance q s
  return (y,.active t)

theorem passive_schedule_source (H : RowHiding P) (q : ReceiverRuntime.Schedule P)
    (mem : PassiveRuntime.Memory H) :
    PassiveRuntime.step H q mem = passiveScheduleSource H q mem := by
  cases mem <;> simp only [PassiveRuntime.step,passiveScheduleSource,passive_view_source]

end EchoOT.BatchOT.Global.M6SimQPT
