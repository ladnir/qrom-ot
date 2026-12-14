import EchoOT.BatchOT.Global.ReceiverWideFocus

/-! # Execute the routed caller query against a tabulated native host -/

noncomputable section
namespace EchoOT.BatchOT.Global.ReceiverWide

open Cslib Cslib.Quantum Cslib.Crypto.Protocols.UC Cslib.Crypto.Protocols.UC.Quantum
open EchoOT.BatchOTq SessionRouting FourPort NativeSequence NativeEval Programmable

variable {P : Params} {W Ref Sid S : Type} {a b : ℕ}
  [Wires W] [Fintype Ref] [DecidableEq Ref] [DecidableEq Sid]

abbrev Joint (P : Params) (W Ref S : Type) [Wires W] [Fintype Ref] :=
  S × DeviceState (Wires.card (Register P W)) Ref Unit

abbrev NativeHandler (P : Params) (W Ref S : Type) [Wires W] [Fintype Ref] :=
  (q : QOp (Register P W) ⊕ (Σ g, FS.SenderSim.RL P g ↪ Register P W)) →
    StateT (Joint P W Ref S) PMF (Target P (Register P W) q)

private def deviceHandler (s : S) :
    (q : QOp (Register P W) ⊕ (Σ _g : Empty, Empty ↪ Register P W)) →
      StateT (Joint P W Ref S) PMF (NativeSequence.Device (Register P W) q) :=
  fun q t => (closedHandler (Register P W) q t.2).map (fun (v,ρ) => (v,(s,ρ)))

/-- The target native query and its routed borrowing map. -/
def routedHash (R : Routing P (PhysicalRouting.Wires P a b)) (e : Fin (a+b) ↪ W)
    (h : HashPort) : QOp (Register P W) ⊕ (Σ g, FS.SenderSim.RL P g ↪ Register P W) :=
  .inr (Sigma.mk (β := fun g => FS.SenderSim.RL P g ↪ Register P W)
    (.inr (.inr (h.command P))) ((R.lend h).trans (placement e)))
variable (H : NativeHandler P W Ref S) (s : S)
  (R : Routing P (PhysicalRouting.Wires P a b)) (st : FS.State P) (e : Fin (a+b) ↪ W)

private theorem run_routed
    (dev : ∀ (op : QOp (Register P W)) ρ, H (.inl op) (s,ρ) = deviceHandler s (.inl op) (s,ρ))
    (hash : ∀ h ρ, H (routedHash R e h) (s,ρ) =
      (deviceHandler s (.inl ((nativeOp R st h).op.map (placement e))) (s,ρ)).map
        (fun (_,t) => (Sum.inr none,t)))
    (hs : List HashPort) (ρ : DeviceState (Wires.card (Register P W)) Ref Unit) :
    ProbOracleComp.runWith H (ProbOracleComp.simulate (placeQuery e) (NativeSequence.run R hs)) (s,ρ) =
    (ProbOracleComp.runWith (closedHandler (Register P W))
      (ProbOracleComp.simulate (wireMap (placement e)) (resolved R st hs)) ρ).map (fun (v,r) => (v,(s,r))) := by
  have dL (u : NativeSequence.Unitary (PhysicalRouting.Wires P a b)) (r : DeviceState (Wires.card (Register P W)) Ref Unit) :
      ProbOracleComp.runWith H (ProbOracleComp.simulate (placeQuery e)
        (NativeSequence.device (L := FS.lend P) (Q := fun _ => Option (FS.Message P)) u)) (s,r) =
      deviceHandler s (.inl (u.op.map (placement e))) (s,r) := by
    unfold NativeSequence.device
    erw [ProbOracleComp.simulate_query]
    erw [ProbOracleComp.runWith_query]
    exact dev _ _
  have dR (u : NativeSequence.Unitary (PhysicalRouting.Wires P a b)) (r : DeviceState (Wires.card (Register P W)) Ref Unit) :
      ProbOracleComp.runWith (closedHandler (Register P W))
        (ProbOracleComp.simulate (wireMap (placement e))
          (NativeSequence.device (L := fun _ : Empty => Empty) (Q := OracleSpec.empty) u)) r =
      closedHandler (Register P W) (.inl (u.op.map (placement e))) r := by
    unfold NativeSequence.device
    erw [ProbOracleComp.simulate_query]
    erw [ProbOracleComp.runWith_query]
  have hL (h : HashPort) (r : DeviceState (Wires.card (Register P W)) Ref Unit) :
      ProbOracleComp.runWith H (ProbOracleComp.simulate (placeQuery e)
        (ProbOracleComp.query (spec := NativeSequence.Ports P (PhysicalRouting.Wires P a b))
          (.inr ⟨h.command P,R.lend h⟩))) (s,r) =
      (closedHandler (Register P W) (.inl ((nativeOp R st h).op.map (placement e))) r).map
        (fun (_,r2) => (none,(s,r2))) := by
    erw [ProbOracleComp.simulate_query]
    simp only [placeQuery,ProbOracleComp.runWith_bind,ProbOracleComp.runWith_query,ProbOracleComp.runWith_pure]
    change (H (routedHash R e h) (s,r)).bind _ = _
    rw [hash]
    simp only [deviceHandler,PMF.map,Function.comp_def,PMF.bind_bind,PMF.pure_bind]
    erw [PMF.bind_bind]
    congr 1
    funext x
    exact PMF.pure_bind _ _
  induction hs generalizing ρ with
  | nil =>
    rw [NativeSequence.run,resolved,ProbOracleComp.simulate_bind,ProbOracleComp.simulate_bind,
      ProbOracleComp.runWith_bind,ProbOracleComp.runWith_bind,dL,dR]
    simp only [ProbOracleComp.simulate_pure,ProbOracleComp.runWith_pure,deviceHandler]
    erw [PMF.bind_map,PMF.map_bind]
    congr 1
    funext x
    symm
    exact PMF.pure_bind _ _
  | cons h hs ih =>
    change ProbOracleComp.runWith H (ProbOracleComp.simulate (placeQuery e) (do
      NativeSequence.device (R.enter h)
      let x ← ProbOracleComp.query (spec := NativeSequence.Ports P (PhysicalRouting.Wires P a b))
        (.inr ⟨h.command P,R.lend h⟩)
      NativeSequence.device (R.leave h)
      let xs ← NativeSequence.run R hs
      pure (x :: xs))) (s,ρ) = _
    conv_lhs => erw [ProbOracleComp.simulate_bind,ProbOracleComp.runWith_bind,dL]
    conv_rhs => rw [resolved,ProbOracleComp.simulate_bind,ProbOracleComp.runWith_bind,dR]
    unfold deviceHandler
    erw [PMF.bind_map,PMF.map_bind]
    dsimp only [Function.comp_apply]
    congr 1
    funext x
    obtain ⟨_,r⟩ := x
    change ProbOracleComp.runWith H _ (s,r) = PMF.map _ (ProbOracleComp.runWith _ _ r)
    conv_lhs => erw [ProbOracleComp.simulate_bind,ProbOracleComp.runWith_bind,hL]
    conv_rhs => erw [ProbOracleComp.simulate_bind,ProbOracleComp.runWith_bind,dR]
    erw [PMF.bind_map,PMF.map_bind]
    dsimp only [Function.comp_apply]
    congr 1
    funext x
    obtain ⟨_,r2⟩ := x
    change ProbOracleComp.runWith H _ (s,r2) = PMF.map _ (ProbOracleComp.runWith _ _ r2)
    conv_lhs => erw [ProbOracleComp.simulate_bind,ProbOracleComp.runWith_bind,dL]
    conv_rhs => erw [ProbOracleComp.simulate_bind,ProbOracleComp.runWith_bind,dR]
    unfold deviceHandler
    erw [PMF.bind_map,PMF.map_bind]
    dsimp only [Function.comp_apply]
    congr 1
    funext x
    obtain ⟨_,r3⟩ := x
    change ProbOracleComp.runWith H _ (s,r3) = PMF.map _ (ProbOracleComp.runWith _ _ r3)
    conv_lhs => erw [ProbOracleComp.simulate_bind,ProbOracleComp.runWith_bind,ih]
    conv_rhs => erw [ProbOracleComp.simulate_bind,ProbOracleComp.runWith_bind]
    simp [PMF.bind_map,PMF.map_bind,ProbOracleComp.simulate_pure,ProbOracleComp.runWith_pure]
    rfl
/-- Exact native interpretation of an arbitrary wide-eval activation. The
host hypotheses concern individual unitary and hash instructions. -/
theorem run_wideQuery (L : Layout P Sid a b) (sid : Sid) (base now : State P Sid)
    (target : FixedTables.ofState st = now.tables sid)
    (foreign : ∀ j, j ≠ sid → now.tables j = base.tables j)
    (dev : ∀ (op : QOp (Register P W)) ρ, H (.inl op) (s,ρ) =
      (closedHandler (Register P W) (.inl op) ρ).map (fun (v,r) => (v,(s,r))))
    (hash : ∀ h ρ,
      let R := PhysicalRouting.routing L sid (answer L base)
      H (routedHash R e h) (s,ρ) =
      (closedHandler (Register P W) (.inl ((nativeOp R st h).op.map (placement e))) ρ).map
        (fun (_,r) => (Sum.inr none,(s,r))))
    (ρ : DeviceState (Wires.card W) Ref Unit) :
    ProbOracleComp.runWith H (wideQuery L sid (answer L base) e) (s,prepare (P := P) ρ) =
      PMF.pure ((),(s,prepare (P := P) (ρ.evolve (place (pubPos e) (xorGate (answer L now)))))) := by
  rw [wideQuery,ProbOracleComp.runWith_map,run_routed H s _ st e dev,
    prepared_bank L sid base now st target foreign e ρ]
  · simp only [PMF.pure_map]; rfl
  · intro h r
    simpa [deviceHandler,PMF.map_comp,Function.comp_def] using hash h r

end EchoOT.BatchOT.Global.ReceiverWide
