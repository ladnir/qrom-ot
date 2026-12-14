import EchoOT.BatchOT.Global.M6SimQPTExplicitPassive

/-! # Sparse exact word source for the passive explicit simulator -/

noncomputable section
set_option backward.isDefEq.respectTransparency false
namespace EchoOT.BatchOT.Global.M6SimQPTExplicit

open Cslib Cslib.Probability
open EchoOT.BatchOT EchoOT.BatchOTq Compact Receiver.Rows
open ReceiverHonestProgram M6HonestQPTSparse

variable {P : Params}

def passiveViewSparse (d : Defaults P) (H : RowHiding P) (c : PassiveCoins H) :
    Code P (Compact.PassiveView P) := do
  let f := firstFlight c.n
  let t ← cellsSparse d.table (readOrder (packetReads f)) []
  let u ← cellsSparse d.table (readOrder (packetReads₂ f (table d.table t))) t
  let l := PassiveView.packet H c (table d.table u)
  let h ← binding l
  let k ← first f
  let y ← get .challenge (code (FS.Digests P) (k,h))
  let ρ := (decode P.Seed y).getD d.seed
  let ts ← cellsSparse d.table (readOrder (zeroTagReads c.sc.η ρ)) []
  let tg := passiveTags (table d.table ts) c.sc.η ρ c.W
  return ⟨f,l,h,ρ,tg,c.ab,c.sc.ζ⟩

theorem passive_view_sparse_eq (d : Defaults P) (H : RowHiding P) (c : PassiveCoins H) :
    passiveView d H c = passiveViewSparse d H c := by
  unfold passiveView passiveViewSparse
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

end EchoOT.BatchOT.Global.M6SimQPTExplicit
