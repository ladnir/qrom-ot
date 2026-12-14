import EchoOT.BatchOT.Global.ReceiverDummy
import EchoOT.BatchOT.Global.ReceiverDummyRealBase

/-! # Stock real execution with an arbitrary corrupt receiver -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
namespace EchoOT.BatchOT.Global.ReceiverDummyReal
open Cslib Cslib.Quantum Cslib.Crypto.Protocols.UC Cslib.Crypto.Protocols.UC.Quantum
open EchoOT.BatchOTq ReceiverReal ReceiverDummy
open Programmable
variable {P : Params} {Sid W α : Type} [Session Sid]

def unrelay :
    (q : QOp W ⊕ (Σ i, ReceiverPublicCaller.Lends P Sid i ↪ W)) →
      ProbOracleComp (Expanded P Sid W) (ReceiverPublicCaller.Input P Sid W q)
  | .inl op => ProbOracleComp.query (spec := Expanded P Sid W) (.inl op)
  | .inr ⟨.inl (.inl p),e⟩ => ProbOracleComp.query (spec := Expanded P Sid W) (.inr ⟨.inl (.inl p),e⟩)
  | .inr ⟨.inl (.inr q),e⟩ =>
    (fun r => match r with | .inr m => m | .inl _ => none) <$>
      ProbOracleComp.query (spec := Expanded P Sid W) (.inr ⟨.inl (.inr (.inr q)),e⟩)
  | .inr ⟨.inr g,e⟩ => ProbOracleComp.query (spec := Expanded P Sid W) (.inr ⟨.inr g,e⟩)

private abbrev relay (P : Params) (Sid : Type) [Session Sid] (κ : ℕ) :=
  outer (ReceiverReal.adversary (P := P) (Sid := Sid)) κ

private theorem relay_step (κ : ℕ) (q : QOp W ⊕ (Σ i, ReceiverPublicCaller.Lends P Sid i ↪ W)) :
    ((((relay P Sid κ).host W).handle q).run ()) =
      (fun v => (v,())) <$> ProbOracleComp.simulate (wireMap (Function.Embedding.inl : W ↪ W ⊕ Empty))
        (unrelay q) := by
  rcases q with op | ⟨(p | a) | g,e⟩
  · rfl
  · erw [QMachine.host_handle_inr,QMachine.gLiftAdversary_handle_party,
      ProbOracleComp.simulate_map,ProbOracleComp.simulate_query]
  · erw [QMachine.host_handle_inr,QMachine.gLiftAdversary_handle_adv]
    simp only [adversary, StateT.run,bind_pure_comp,ProbOracleComp.simulate_map,
      ProbOracleComp.simulate_query,liftNetImportsWithG,unrelay,Functor.map_map]
    have he : (Function.Embedding.ofIsEmpty : Empty ↪ Empty ⊕ Empty).trans (resolve (O := Empty) e) =
        e.trans (Function.Embedding.inl : W ↪ W ⊕ Empty) := Subsingleton.elim _ _
    change _ <$> ProbOracleComp.query (spec := Expanded P Sid (W ⊕ Empty))
        (.inr ⟨.inl (.inr (.inr a)),_⟩) =
      _ <$> ProbOracleComp.query (spec := Expanded P Sid (W ⊕ Empty))
        (.inr ⟨.inl (.inr (.inr a)),_⟩)
    congr 1
    · funext x; cases x <;> rfl
    · rw [he]
  · erw [QMachine.host_handle_inr,QMachine.gLiftAdversary_handle_setup,
      ProbOracleComp.simulate_map,ProbOracleComp.simulate_query]

private theorem relay_from (κ : ℕ) (Y : ProbOracleComp (ReceiverPublicCaller.Input P Sid W) α) :
    ((relay P Sid κ).host W).runFrom Y () =
      (fun v => (v,())) <$> ProbOracleComp.simulate (wireMap (Function.Embedding.inl : W ↪ W ⊕ Empty))
        (ProbOracleComp.simulate unrelay Y) := by
  induction Y using ProbOracleComp.induction with
  | pure _ => rfl
  | sample_bind n k ih =>
    simp only [Machine.runFrom_bind,Machine.runFrom_sample,ProbOracleComp.simulate_bind,
      ProbOracleComp.simulate_sample,bind_map_left,map_bind,ih]
  | query_bind q k ih =>
    rw [Machine.runFrom_bind,Machine.runFrom_query]
    erw [relay_step (P := P) (Sid := Sid) κ q]
    simp only [ProbOracleComp.simulate_bind,ProbOracleComp.simulate_query,bind_map_left,map_bind,ih]

theorem relay_link (κ : ℕ) (Y : ProbOracleComp (ReceiverPublicCaller.Input P Sid W) α) :
    ((relay P Sid κ).host W).link Y =
      ProbOracleComp.simulate (wireMap (Function.Embedding.inl : W ↪ W ⊕ Empty))
        (ProbOracleComp.simulate unrelay Y) := by
  unfold Machine.link
  change (ProbOracleComp.sample (pure ()) >>= _) = _
  rw [ProbOracleComp.sample_pure,pure_bind,relay_from,Functor.map_map]
  exact id_map _

variable [Nonempty P.Table] [Nonempty P.Seed] [Nonempty {Δ : P.L // P.π Δ = 1}]
  [Nonempty P.Salt] [Nonempty P.Offset] [Nonempty P.OutSalt]

private abbrev front (sid : Sid) (encS : ProbComp P.EncCoins) (κ : ℕ) :=
  ((protocol sid encS κ {1}).routeCorrupt {1}).shareRight

private def trim (q : QOp W ⊕ (Σ i, WireL P Sid i ↪ W)) : ProbOracleComp (Expanded P Sid W)
    (Expanded P Sid W q) :=
  ProbOracleComp.simulate unrelay (narrow q)

private theorem front_step (sid : Sid) (encS : ProbComp P.EncCoins) (κ : ℕ)
    (q : QOp W ⊕ (Σ i, WireL P Sid i ↪ W)) (s : ReceiverRealReads.Memory P) :
    ((front sid encS κ).host W).runFrom (trim q) s =
      (((front sid encS κ).host W).handle q).run s := by
  rcases q with op | ⟨(p | (⟨i,x⟩ | a)) | g,e⟩
  · exact Machine.runFrom_query _ _ _
  · exact Machine.runFrom_query _ _ _
  · change ((front sid encS κ).host W).runFrom (pure _) s = _
    rw [Machine.runFrom_pure,QMachine.host_handle_inr,QMachine.shareRight_handle_inl]
    by_cases hi : i ∈ ({1} : Finset (Fin 2))
    · erw [QMachine.routeCorrupt_handle_inr_inl_of_mem _ _ hi]
      simp [protocol,StateT.run_map,hi]
      rfl
    · erw [QMachine.routeCorrupt_handle_inr_inl_of_notMem _ _ hi]
      rfl
  · unfold trim
    simp only [narrow,ProbOracleComp.simulate_map,ProbOracleComp.simulate_query,unrelay,
      Machine.runFrom_map,Machine.runFrom_query,
      QMachine.shareRight_handle_inl,QMachine.routeCorrupt_handle_inr_inr,
      StateT.run_map,Functor.map_map]
    simp only [StateT.run,Functor.map_map]
    rfl
  · exact Machine.runFrom_query _ _ _

private theorem front_from (sid : Sid) (encS : ProbComp P.EncCoins) (κ : ℕ)
    (Y : ProbOracleComp (Expanded P Sid W) α) (s : ReceiverRealReads.Memory P) :
    ((front sid encS κ).host W).runFrom (ProbOracleComp.simulate trim Y) s =
      ((front sid encS κ).host W).runFrom Y s := by
  induction Y using ProbOracleComp.induction generalizing s with
  | pure _ => rfl
  | sample_bind _ _ ih =>
    simp only [ProbOracleComp.simulate_bind,ProbOracleComp.simulate_sample,
      Machine.runFrom_bind,ih]
  | query_bind q _ ih =>
    erw [ProbOracleComp.simulate_bind,ProbOracleComp.simulate_query,Machine.runFrom_bind,
      front_step sid encS κ q s,Machine.runFrom_bind, Machine.runFrom_query]
    exact bind_congr fun _ => ih _ _

private theorem front_link (sid : Sid) (encS : ProbComp P.EncCoins) (κ : ℕ)
    (Y : ProbOracleComp (Expanded P Sid W) α) :
    ((front sid encS κ).host W).link (ProbOracleComp.simulate unrelay
      (ProbOracleComp.simulate narrow Y)) = ((front sid encS κ).host W).link Y := by
  rw [ProbOracleComp.simulate_simulate]
  unfold Machine.link
  exact bind_congr fun s => congrArg (Functor.map Prod.fst) (front_from sid encS κ Y s)

variable [DecidableEq Sid] {AdvQ AdvR : Type} {LAdv : ℕ → AdvQ → Type}

private theorem peel (sid : Sid) (encS : ProbComp P.EncCoins) (A : Adv P Sid AdvQ AdvR LAdv)
    (Z : Env P Sid AdvQ AdvR LAdv) (κ : ℕ) (z : List Bool) :
    qgExec (publicSetup (P := P) (Sid := Sid)) (protocol sid encS) A {1} Z κ z =
      ((front sid encS κ).comp (publicSetup (P := P) (Sid := Sid) κ)).run
        (((outer A κ).host (Z.Reg κ)).link (Z κ z)) (zeroExtend (Z.init κ z) (Wires.card (A.Reg κ))) :=
  (QMachine.run_comp_assoc (outer A κ) (front sid encS κ) (publicSetup (P := P) (Sid := Sid) κ) _ _).trans
    (QMachine.run_comp _ _ _ _)

set_option maxHeartbeats 1200000 in
/-- The stock global real experiment with an arbitrary public adversary is
exactly its receiver-relay execution against the joint caller. -/
theorem execution_eq (sid : Sid) (encS : ProbComp P.EncCoins) (A : Adv P Sid AdvQ AdvR LAdv)
    (Z : Env P Sid AdvQ AdvR LAdv) (κ : ℕ) (z : List Bool) :
    qgExec (publicSetup (P := P) (Sid := Sid)) (protocol sid encS) A {1} Z κ z =
      ReceiverReal.execution sid encS (joint A Z) κ z := by
  rw [ReceiverReal.execution_eq_shared,peel,peel]
  let Y := (((outer A κ).host (Z.Reg κ)).link (Z κ z))
  let ρ := zeroExtend (Z.init κ z) (Wires.card (A.Reg κ))
  let M := (front sid encS κ).comp (publicSetup (P := P) (Sid := Sid) κ)
  change M.run Y ρ = M.run (((relay P Sid κ).host _).link (ProbOracleComp.simulate narrow Y))
    (zeroExtend ρ (Wires.card Empty))
  rw [relay_link,run_empty]
  unfold M
  rw [QMachine.run_comp,QMachine.run_comp,front_link]

end EchoOT.BatchOT.Global.ReceiverDummyReal
