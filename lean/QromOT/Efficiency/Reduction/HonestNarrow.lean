import QromOT.Efficiency.Reduction.HonestDirectReplay

namespace QromOT.BatchOT.Global.CertifiedFixed
open Cslib Cslib.Quantum Cslib.Crypto.Protocols.UC Cslib.Crypto.Protocols.UC.Quantum
open QromOT.BatchOTq QromOT.BatchOTq.Receiver.Rows AuthenticatedLayout AuthReceiverReplay SessionRouting
open AuthReceiverReplayCaller (LocalL LocalR LegacyL LegacyR narrow narrowCall liftStep)

set_option backward.isDefEq.respectTransparency false

variable {P : Params} {Sid W Ref S : Type} [Session Sid]
  [Wires W] [Fintype Ref] [DecidableEq Ref]

/-- Prepared public eval commutes with the actual narrowing compiler. Routed
party proxies are treated the same way as by the original authenticated caller. -/
theorem run_preparing_narrow {α : Type}
    (prep : S → PMF S) (base : S → Word (A P Sid) → Word (B P))
    (step : ∀ j, S → PMF (LegacyR P j × S)) (κ : ℕ)
    (Y : ProbOracleComp (Ports P Sid W (LocalL P κ) (LocalR P)) α)
    (s : Runtime W Ref S) :
    ProbOracleComp.runWith (preparingHandler (L := LegacyL P κ) prep base step) (narrow κ Y) s =
      ProbOracleComp.runWith (preparingHandler (L := LocalL P κ) prep base (liftStep step)) Y s := by
  rw [narrow, ProbOracleComp.runWith_simulate]
  congr 1
  funext q x
  rcases q with op | ⟨(p | p | q) | ⟨⟩,e⟩
  · exact ProbOracleComp.runWith_query _ _ _
  · exact ProbOracleComp.runWith_query _ _ _
  · obtain ⟨s,ρ⟩ := x
    simp [narrowCall, ProbOracleComp.runWith_pure, preparingHandler, oldHandler, liftStep]
  · simp [narrowCall, ProbOracleComp.runWith_map, ProbOracleComp.runWith_query, preparingHandler, oldHandler,
      liftStep, PMF.map_comp, Function.comp_def]
  · exact ProbOracleComp.runWith_query _ _ _



variable [Nonempty P.Table]

noncomputable def honestLegacyStep (H : RowHiding P) (base : FixedTables.Tables P)
    (ch : CorruptSender.Lattice.Challenge P) :
    ∀ j, HonestPublicState H → PMF (LegacyR P j × HonestPublicState H)
  | .inl p, s => honestLocalStep H base ch (.inl p) s
  | .inr q, s => (honestLocalStep H base ch (.inr (.inr q)) s).map
      (Prod.map (Sum.elim (fun _ => none) id) id)

omit [Session Sid] in
theorem lift_honestLegacyStep (H : RowHiding P) (base : FixedTables.Tables P)
    (ch : CorruptSender.Lattice.Challenge P) :
    liftStep (honestLegacyStep H base ch) = honestLocalStep H base ch := by
  funext j s
  rcases j with ⟨i,y⟩ | h | q
  · cases s
    rfl
  · rfl
  · obtain ⟨st,front⟩ := s
    simp only [liftStep, honestLegacyStep, honestLocalStep, PMF.map_bind, PMF.map_comp]
    rfl

end QromOT.BatchOT.Global.CertifiedFixed
