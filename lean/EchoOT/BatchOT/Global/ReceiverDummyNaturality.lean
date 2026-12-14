import EchoOT.BatchOT.Global.ReceiverDummy
import EchoOT.BatchOT.Global.ReceiverDummyIdealPorts
import CslibFrontier.Crypto.Protocols.UC.Machine.Simulate

/-! # Folding the adversary preserves public access to the full setup -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
namespace EchoOT.BatchOT.Global.ReceiverDummy
open Cslib Cslib.Quantum Cslib.Crypto.Protocols.UC Cslib.Crypto.Protocols.UC.Quantum
open EchoOT.BatchOTq Programmable ReceiverDummyIdeal

variable {P : Params} {Sid W AQ AR α : Type} [Session Sid] {LA : ℕ → AQ → Type}

abbrev fullL (P : Params) (Sid : Type) [Session Sid] :=
  SetupPorts.FullL (ReceiverReal.SetupL P Sid) (fun _ => ControlLend P Sid)

abbrev fullInput (P : Params) (Sid W : Type) [Session Sid] :=
  QPorts W (Sum.elim (Sum.elim (LP P) (fun _ : ReceiverRuntime.Schedule P => Empty)) (fullL P Sid 0))
    (execSpec 2 (BatchInput P) (OTOutput P.Output) (ReceiverRuntime.Schedule P) (Option (FS.Message P)) ⊕ₒ
      (PublicSpec ⊕ₒ ControlSpec P Sid))

private def embedCall (q : QOp W ⊕ (Σ i, WireL P Sid i ↪ W)) :
    ProbOracleComp (fullInput P Sid W) (Expanded P Sid W q) :=
  ProbOracleComp.simulate SetupPorts.includePublic (narrow q)

private theorem embed_run (Y : ProbOracleComp (Expanded P Sid W) α) :
    ProbOracleComp.simulate embedCall Y =
      ProbOracleComp.simulate (SetupPorts.includePublic (ControlSpec := ControlSpec P Sid)
        (ControlL := ControlLend P Sid)) (ProbOracleComp.simulate narrow Y) := by
  rw [ProbOracleComp.simulate_simulate]
  rfl

private theorem host_step (A : Adv P Sid AQ AR LA) (κ : ℕ) (W : Type)
    (q : QOp W ⊕ (Σ i, Sum.elim (Sum.elim (LP P) (LA κ)) (ReceiverReal.SetupL P Sid κ) i ↪ W))
    (s : (A κ {1}).State) :
    ((fullOuter A κ {1}).host W).runFrom
      (SetupPorts.includePublic (ControlSpec := ControlSpec P Sid) (ControlL := ControlLend P Sid) q) s =
      ProbOracleComp.simulate embedCall ((((outer A κ).host W).handle q).run s) := by
  rcases q with op | ⟨(p | j) | g,e⟩
  · erw [SetupPorts.includePublic_device, Machine.runFrom_query,QMachine.host_handle_inl,
      QMachine.host_handle_inl,ProbOracleComp.simulate_map,ProbOracleComp.simulate_query]
    rfl
  · erw [SetupPorts.includePublic_other,Machine.runFrom_query,QMachine.host_handle_inr,QMachine.host_handle_inr,
      QMachine.gLiftAdversary_handle_party,QMachine.gLiftAdversary_handle_party]
    simp only [ProbOracleComp.simulate_map,ProbOracleComp.simulate_query,wireMap_inr,embedCall]
    rfl
  · erw [SetupPorts.includePublic_other,Machine.runFrom_query,QMachine.host_handle_inr,QMachine.host_handle_inr,
      QMachine.gLiftAdversary_handle_adv,QMachine.gLiftAdversary_handle_adv]
    simp only [widen,clean,StateT.run,ProbOracleComp.simulate_simulate]
    apply congrArg (fun f => ProbOracleComp.simulate f (((A κ {1}).handle j).run s))
    funext i
    rcases i with o | ⟨(p | n) | g,e'⟩ <;>
      simp only [cleanCall,ProbOracleComp.simulate_query,ProbOracleComp.simulate_pure,
        ProbOracleComp.simulate_map, SetupPorts.includePublic, liftNetImportsWithG,
        wireMap,embedCall,narrow]
  · erw [SetupPorts.includePublic_setup,Machine.runFrom_query,QMachine.host_handle_inr,QMachine.host_handle_inr,
      QMachine.gLiftAdversary_handle_setup,QMachine.gLiftAdversary_handle_setup]
    simp only [ProbOracleComp.simulate_map,ProbOracleComp.simulate_query,wireMap_inr,embedCall]
    rfl

/-- Linking the arbitrarily wired adversary after exposing the environment's public
setup projection gives exactly the lifted joint program, before any oracle is run. -/
theorem full_link (A : Adv P Sid AQ AR LA) (Z : Env P Sid AQ AR LA) (κ : ℕ) (z : List Bool) :
    (((fullOuter A κ {1}).host (Z.Reg κ)).link
      ((SetupPorts.liftEnvironment (ControlL := fun _ => ControlLend P Sid) (ControlSpec := ControlSpec P Sid) Z) κ z)) =
      ((SetupPorts.liftEnvironment (ControlL := fun _ => ControlLend P Sid) (ControlSpec := ControlSpec P Sid)
        (joint A Z)) κ z) := by
  let M := (fullOuter A κ {1}).host (Z.Reg κ)
  let N := (outer A κ).host (Z.Reg κ)
  have part (s : (A κ {1}).State) := Machine.runFrom_simulate_left M N id
    (SetupPorts.includePublic (ControlSpec := ControlSpec P Sid) (ControlL := ControlLend P Sid)) embedCall
    (fun q s => by simpa only [Prod.map_id,id_map,id_eq] using host_step A κ (Z.Reg κ) q s)
    (Z κ z) s
  change M.link (ProbOracleComp.simulate SetupPorts.includePublic (Z κ z)) =
    ProbOracleComp.simulate SetupPorts.includePublic (ProbOracleComp.simulate narrow (N.link (Z κ z)))
  rw [← embed_run]
  simp only [Machine.link,ProbOracleComp.simulate_bind,ProbOracleComp.simulate_sample,ProbOracleComp.simulate_map]
  apply bind_congr
  intro s
  have h := part s
  simp only [Prod.map_id,id_map,id_eq] at h
  erw [h]
  rfl

end EchoOT.BatchOT.Global.ReceiverDummy
