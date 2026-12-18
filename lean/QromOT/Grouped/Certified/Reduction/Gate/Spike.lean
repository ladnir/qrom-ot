import QromOT.Grouped.Certified.Reduction.Gate.Circuit
import QromOT.Efficiency.Oracle.Gate.Dispatch
import QromOT.Grouped.Certified.Reduction.Table

/-! # X4g1 (spike S3): issuing the gate family runs the caller's oracle gate

The binary gate machinery (`CertifiedGate.compile`, `Plan.issue`, `Plan.run` via `run_lent`)
is generic in the parameter type, so it applies verbatim to the four-way gate family
`GateCircuit Sid`. `gate_run`: issuing the compiled plan at `gateParam k sid c c' l l'` with
enough scratch wires evolves the device by `xorGate` of the caller's oracle answer
`(encoding k).answerAt sid (overlay l (table …)) (foreignAnswer k (foreignOverlay l' …))`
(`gateReply_param`), and leaves the scratch wires zero.

`view_table`: for X4o's classical table view `a`, the local overlay of the gate parameter is
`a.cache ++ a.patch` (`overlay_append`) over the local bank table, so at a view of typed seeds
(`TableView.ofSeeds`, `ofSeeds_table`) `gate_run` answers the target session from `a.table`.
-/
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1600000
set_option synthInstance.maxSize 4096
namespace QromOT.BatchOT.Grouped.Lattice.Certified.Gate
open Cslib Cslib.Quantum Cslib.Crypto.Protocols.UC Cslib.Crypto.Protocols.UC.Quantum
open QromOT.BatchOTq QromOT.BatchOT.Grouped.Shape QromOT.BatchOT.Grouped.Shape.Encoding
open QromOT.BatchOT.Grouped.Lattice.FourWay QromOT.BatchOT.Grouped.Lattice.Certified.Seeded
open QromOT.BatchOT.Global QromOT.BatchOT.Global.CertifiedGate
open FS.Seeded FS.Growing

variable {Sid : Type} [Session Sid] [DecidableEq Sid]
variable {W Ref : Type} [Wires W] [Fintype Ref] [DecidableEq Ref]

/-- **The issued gate family is the caller's oracle gate.** -/
theorem gate_run (D : GateCircuit Sid) (k : ℕ) (sid : Sid) {m m' : ℕ}
    (c : Seed (polyHashes k) m) (c' : ForeignSeed (polyForeign Sid k) m')
    (l : List (Entry k)) (l' : List (ForeignEntry Sid k)) {s : ℕ}
    (hs : D.work (gateParam k sid c c' l l') ≤ s)
    (e : Fin (gateInput Sid (gateParam k sid c c' l l') +
      gateOutput (gateParam k sid c c' l l')) ↪ W)
    (t : CertifiedGate.Device W Ref) {α : Type} (r : α) :
    ProbOracleComp.runWith (closedHandler (W ⊕ Fin s))
      (ProbOracleComp.simulate (wireMap (resolve e))
        ((compile D (gateParam k sid c c' l l')).issue s >>= fun _ => pure r))
        (zeroExtend t s) =
    pure (r, zeroExtend (t.evolve (place (e.trans Wires.equiv.toEmbedding)
      (xorGate ((encoding (Sid := Sid) k).answerAt sid (overlay l (Seeded.table (polyHashes k) c))
        (foreignAnswer k (foreignOverlay l' (foreignTable (polyForeign Sid k) c'))))))) s) := by
  rw [Plan.run (f := gateReply Sid (gateParam k sid c c' l l')) ⟨hs, D.correct _⟩ e t r,
    gateReply_param]

omit [DecidableEq Sid] in
/-- The table of a classical table view is one overlay of its cache and patch. -/
theorem view_table (a : TableView Sid) :
    a.table = overlay (a.cache ++ a.patch) (TableWords.bankTable a.k a.loc) :=
  (overlay_append _ _ _).symm

end QromOT.BatchOT.Grouped.Lattice.Certified.Gate
