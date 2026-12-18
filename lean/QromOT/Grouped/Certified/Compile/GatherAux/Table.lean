import QromOT.Grouped.Certified.Compile.Gather
import QromOT.Grouped.Certified.Reduction.Table

/-! # X1g: the table fetcher of X4o gathers in every order

`tableFetch Sid Op` reads `pure (a.table x)`, so `Fetcher.gathersAt_table` applies: it gathers in
every enumeration and has the canonical `Fetcher.Orders` (no D0). X4m1 and X5m1 instantiate the
compiled programs at `tableFetch` (or a `comap` of it, `Fetcher.Orders.comap`) with
`tableFetch_orders`. Kept apart from `Compile/Gather.lean` so that the program files do not import
the reduction table stack.
-/
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1600000
set_option synthInstance.maxSize 4096

namespace QromOT.BatchOT.Grouped.Lattice.Certified
open QromOT.BatchOT.Grouped.Shape

variable {Op : Type} [DecidableEq Op]

/-- The table fetcher of X4o gathers in every order. -/
theorem tableFetch_gathers (Sid : Type) [Global.Session Sid] [Finite Op] {ι : Type} [Fintype ι]
    (e : ι ≃ Fin (Fintype.card ι)) : (tableFetch Sid Op).GathersAt e :=
  Fetcher.gathersAt_table _ (fun a => a.table) (fun _ _ => rfl) e

/-- **The table fetcher of X4o has the orders** (D0-free). -/
theorem tableFetch_orders (Sid : Type) [Global.Session Sid] [Finite Op] :
    (tableFetch Sid Op).Orders :=
  Fetcher.orders_table _ (fun a => a.table) (fun _ _ => rfl)

end QromOT.BatchOT.Grouped.Lattice.Certified
