import EchoOT.BatchOT.Global.OTFold
import EchoOT.BatchOT.Global.OTRealInit

/-! # Absorbing both global public callers in the real batch OT experiment -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
namespace EchoOT.BatchOT.Global.OTFold
open Cslib Cslib.Quantum Cslib.Crypto.Protocols.UC Cslib.Crypto.Protocols.UC.Quantum
open EchoOT.BatchOTq GlobalLayout Programmable ReceiverDummy ReceiverDummyReal
variable {P : Params} {Sid AQ AR W α : Type} [Session Sid] [DecidableEq Sid] {LA : ℕ → AQ → Type}
  [Nonempty P.Table] [Nonempty P.Seed] [Nonempty P.OutSeed]
  [Nonempty {Δ : P.L // P.π Δ = 1}] [Nonempty P.Salt] [Nonempty P.Offset] [Nonempty P.OutSalt]

private abbrev front (sid : Sid) (encS : ProbComp P.EncCoins) (keyS : ProbComp P.KeyCoins)
    (κ : ℕ) (C : Finset (Fin 2)) :=
  ((OTReal.protocol sid encS keyS κ C).routeCorrupt C).shareRight

private def trim (q : QOp W ⊕ (Σ i, WireL P Sid i ↪ W)) : ProbOracleComp (Expanded P Sid W)
    (Expanded P Sid W q) := ProbOracleComp.simulate unrelay (narrow q)

omit [DecidableEq Sid] in
private theorem step (sid : Sid) (encS : ProbComp P.EncCoins) (keyS : ProbComp P.KeyCoins)
    (κ : ℕ) (C : Finset (Fin 2)) (hc : C ≠ {1})
    (q : QOp W ⊕ (Σ i, WireL P Sid i ↪ W)) (s : (front sid encS keyS κ C).State) :
    ((front sid encS keyS κ C).host W).runFrom (trim q) s =
      (((front sid encS keyS κ C).host W).handle q).run s := by
  rcases q with op | ⟨(p | (⟨i,x⟩ | a)) | g,e⟩
  · exact Machine.runFrom_query _ _ _
  · exact Machine.runFrom_query _ _ _
  · change ((front sid encS keyS κ C).host W).runFrom (pure _) s = _
    rw [Machine.runFrom_pure,QMachine.host_handle_inr,QMachine.shareRight_handle_inl]
    by_cases hi : i ∈ C
    · erw [QMachine.routeCorrupt_handle_inr_inl_of_mem _ _ hi]
      have hp : ∀ t, (((OTReal.protocol sid encS keyS κ C).handle (.inl (i,x))).run t) = pure (none,t) := by
        rw [OTReal.protocol_other sid encS keyS κ C hc]
        intro t
        change pure (OTReal.inputs C i x t) = _
        simp [OTReal.inputs,hi]
      rw [StateT.run_map,hp, map_pure, ProbOracleComp.simulate_pure]
    · erw [QMachine.routeCorrupt_handle_inr_inl_of_notMem _ _ hi]
      rfl
  · unfold trim
    simp only [narrow,ProbOracleComp.simulate_map,ProbOracleComp.simulate_query,unrelay,
      Machine.runFrom_map,Machine.runFrom_query,QMachine.shareRight_handle_inl,
      QMachine.routeCorrupt_handle_inr_inr,StateT.run_map,Functor.map_map]
    simp only [StateT.run,Functor.map_map]
    rfl
  · exact Machine.runFrom_query _ _ _

omit [DecidableEq Sid] in
private theorem link (sid : Sid) (encS : ProbComp P.EncCoins) (keyS : ProbComp P.KeyCoins)
    (κ : ℕ) (C : Finset (Fin 2)) (hc : C ≠ {1})
    (Y : ProbOracleComp (Expanded P Sid W) α) :
    ((front sid encS keyS κ C).host W).link (ProbOracleComp.simulate unrelay
      (ProbOracleComp.simulate narrow Y)) = ((front sid encS keyS κ C).host W).link Y := by
  rw [ProbOracleComp.simulate_simulate]
  let F := (front sid encS keyS κ C).host W
  suffices h : ∀ s, F.runFrom (ProbOracleComp.simulate trim Y) s = F.runFrom Y s by
    unfold Machine.link
    exact bind_congr fun s => congrArg (Functor.map Prod.fst) (h s)
  intro s
  induction Y using ProbOracleComp.induction generalizing s with
  | pure _ => rfl
  | sample_bind _ _ ih =>
    simp only [ProbOracleComp.simulate_bind,ProbOracleComp.simulate_sample,Machine.runFrom_bind,ih]
  | query_bind q _ ih =>
    erw [ProbOracleComp.simulate_bind,ProbOracleComp.simulate_query,Machine.runFrom_bind,
      step sid encS keyS κ C hc q s,Machine.runFrom_bind,Machine.runFrom_query]
    exact bind_congr fun _ => ih _ _

private theorem peel (sid : Sid) (encS : ProbComp P.EncCoins) (keyS : ProbComp P.KeyCoins)
    (C : Finset (Fin 2)) (A : Adv P Sid AQ AR LA) (Z : Env P Sid AQ AR LA) (κ : ℕ) (z : List Bool) :
    qgExec (ReceiverReal.publicSetup (P := P) (Sid := Sid)) (OTReal.protocol sid encS keyS) A C Z κ z =
      ((front sid encS keyS κ C).comp (ReceiverReal.publicSetup (P := P) (Sid := Sid) κ)).run
        (((outer (pin A C) κ).host (Z.Reg κ)).link (Z κ z)) (zeroExtend (Z.init κ z) (Wires.card (A.Reg κ))) :=
  (QMachine.run_comp_assoc (outer (pin A C) κ) (front sid encS keyS κ C)
    (ReceiverReal.publicSetup (P := P) (Sid := Sid) κ) _ _).trans (QMachine.run_comp _ _ _ _)

/-- The actual joint caller retains both private registers and both clients'
public superposition queries. -/
theorem real_execution (sid : Sid) (encS : ProbComp P.EncCoins) (keyS : ProbComp P.KeyCoins)
    (C : Finset (Fin 2)) (hc : C ≠ {1}) (A : Adv P Sid AQ AR LA) (Z : Env P Sid AQ AR LA)
    (κ : ℕ) (z : List Bool) :
    qgExec (ReceiverReal.publicSetup (P := P) (Sid := Sid)) (OTReal.protocol sid encS keyS) A C Z κ z =
      qgExec (ReceiverReal.publicSetup (P := P) (Sid := Sid)) (OTReal.protocol sid encS keyS)
        ReceiverReal.adversary C (caller A C Z) κ z := by
  rw [peel,peel]
  let Y := (((outer (pin A C) κ).host (Z.Reg κ)).link (Z κ z))
  let ρ := zeroExtend (Z.init κ z) (Wires.card (A.Reg κ))
  let M := (front sid encS keyS κ C).comp (ReceiverReal.publicSetup (P := P) (Sid := Sid) κ)
  change M.run Y ρ = M.run (((outer (ReceiverReal.adversary (P := P) (Sid := Sid)) κ).host _).link
    (ProbOracleComp.simulate narrow Y)) (zeroExtend ρ (Wires.card Empty))
  erw [relay_link,run_empty]
  unfold M
  rw [QMachine.run_comp,QMachine.run_comp,link sid encS keyS κ C hc]

end EchoOT.BatchOT.Global.OTFold
