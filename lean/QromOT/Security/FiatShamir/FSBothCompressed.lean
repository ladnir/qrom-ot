import QromOT.Security.FiatShamir.Sim.World

/-! # The both-corrupt simulator with four compressed quantum oracles -/
noncomputable section
namespace QromOT.BatchOT.FS.Both
open QromOT.BatchOTq Cslib Cslib.Quantum Cslib.Quantum.CompressedOracle
open Cslib.Crypto.Protocols.UC Cslib.Crypto.Protocols.UC.Quantum RoutedOracle
open Receiver.Sim (FLend FSpec)
open ReceiverExchange (OuterRep)
open KeyMemory (FourL FourR)
variable {P : Params}

abbrev Mail (P : Params) := Option (Message P) × Option (Message P)
abbrev Imports (P : Params) (W : Type) := QPorts W (Sum.elim (FLend P) (FourL P)) (FSpec P ⊕ₒ FourR P)

def queryNet : (q : Query P) → Mail P → ProbOracleComp (Imports P (Empty ⊕ lend P q)) (OuterRep P × Mail P)
  | .deliver _,s => pure (.inr none,s)
  | .inject i m,s => pure (.inr none,if i = 0 then (some m,s.2) else (s.1,some m))
  | .read i,s => pure (.inr (if i = 0 then s.1 else s.2),s)
  | .main,s => do
    let _ ← ProbOracleComp.query (spec := Imports P _) (.inr ⟨.inr (.inl (.inl (.query (fun _ => false)))),Function.Embedding.inr⟩)
    return (.inr none,s)
  | .bind,s => do
    let _ ← ProbOracleComp.query (spec := Imports P _) (.inr ⟨.inr (.inl (.inr (.query (fun _ => false)))),Function.Embedding.inr⟩)
    return (.inr none,s)
  | .first,s => do
    let _ ← ProbOracleComp.query (spec := Imports P _) (.inr ⟨.inr (.inr (.inl (.query (fun _ => false)))),Function.Embedding.inr⟩)
    return (.inr none,s)
  | .challenge,s => do
    let _ ← ProbOracleComp.query (spec := Imports P _) (.inr ⟨.inr (.inr (.inr (.query (fun _ => false)))),Function.Embedding.inr⟩)
    return (.inr none,s)

def controller (P : Params) : SimWorld.controller P (FourL P) (FourR P) where
  State := Mail P
  init := pure (none,none)
  handle
    | .inl _ => fun s => pure (.inl none,s)
    | .inr q => queryNet q

variable [Nonempty P.Table] [Nonempty P.Seed]
abbrev withTables := (controller P).comp (Compact.Parallel.keepRight (Oracles.tables P) (FLend P) (FSpec P))
abbrev withCompressed := (controller P).comp (Compact.Parallel.keepRight (Oracles.compressed P) (FLend P) (FSpec P))

theorem switchBackend (κ : ℕ) (C : Finset (Fin 2)) :
    Compact.RunEq (SimWorld.world (withCompressed (P := P)) κ C) (SimWorld.world (withTables (P := P)) κ C) :=
  SimWorld.world_congr _ (Oracles.four_run P) κ C

theorem compressed_budget : (withCompressed (P := P)).IsBounded 1 := by
  refine ⟨.pure _ _, ?_⟩
  rintro (a | q) ⟨s,t⟩
  · exact .pure _ _
  · cases q with
    | deliver | read | inject => exact .pure _ _
    | main | bind | first | challenge =>
      exact ((OracleComp.IsCostBounded.query _).bind (m := 0) fun _ => OracleComp.IsCostBounded.pure _ _).mono (by decide)

def localize (s : (withTables (P := P)).State) : Local P :=
  ⟨s.2.1.1,s.2.1.2,⟨s.2.2.1,s.2.2.2⟩,s.1.1,s.1.2⟩

theorem tableInit : (withTables (P := P)).init.eval.map localize = (machine (P := P)).init.eval := by
  simp only [withTables,controller,QMachine.comp,Compact.Parallel.keepRight,Oracles.tables,
    Oracles.twoTables,Compact.Parallel.pair,machine,RO.init,ProbComp.eval_bind,ProbComp.eval_uniform,ProbComp.eval_pure,
    PMF.bind_bind,PMF.pure_bind]
  change PMF.map (fun u : Mail P × ((P.Table × P.BindTable) × (P.Flight1 → BitVec P.wb) × (Digests P → P.Seed)) =>
    (⟨u.2.1.1,u.2.1.2,⟨u.2.2.1,u.2.2.2⟩,u.1.1,u.1.2⟩ : Local P)) _ = _
  simp only [PMF.map_bind,PMF.pure_map]
  conv_lhs => arg 2; ext H; arg 2; ext F; rw [PMF.bind_comm]
  conv_lhs => arg 2; ext H; rw [PMF.bind_comm]
  conv_lhs => rw [PMF.bind_comm]
  apply congrArg (PMF.bind _)
  funext T
  conv_lhs => arg 2; ext H; rw [PMF.bind_comm]
  conv_lhs => rw [PMF.bind_comm]
  apply congrArg (PMF.bind _)
  funext G
  rw [PMF.bind_comm]

abbrev TabReg := (Empty ⊕ KeyMemory.Reg) ⊕ Empty
private def pos : Reg ≃ TabReg := Equiv.equivOfIsEmpty _ _

set_option maxHeartbeats 2200000 in
theorem tableWorld (κ : ℕ) :
    Compact.RunEq (SimWorld.world (withTables (P := P)) κ Finset.univ) (joint (P := P) κ) := by
  intro W Ref α _ _ _ Z ψ
  let T := SimWorld.world (withTables (P := P)) κ Finset.univ
  let J := joint (P := P) κ
  refine (QMachine.run_eq_of_map T (QMachine.place J pos) (Prod.map localize id) ?_ ?_ Z ψ).trans
    (QMachine.place_run J pos Z ψ)
  · change J.init.eval = T.init.eval.map _
    unfold J T joint SimWorld.world
    rw [QMachine.comp_init_eval,QMachine.comp_init_eval]
    change ((BatchOTq.Passive.SimP.FqB P κ).init.eval.bind fun bs => machine.init.eval.map (fun l : Local P => (l,bs))) = _
    change _ = (((BatchOTq.Passive.SimP.FqB P κ).init.eval.bind fun bs => withTables.init.eval.map (fun v => (v,bs))).map (Prod.map localize id))
    rw [← tableInit,PMF.map_bind]
    apply congrArg (PMF.bind _)
    funext bs
    rw [PMF.map_comp,PMF.map_comp]
    rfl
  · rintro (⟨i,x⟩ | ⟨i,x⟩ | q) ⟨⟨⟨s,r⟩,⟨t,g⟩,f,h⟩,bs⟩
    · rcases fin_two_cases i with rfl | rfl <;> rfl
    · rfl
    · cases q with
      | deliver | read => rfl
      | inject i m => rcases fin_two_cases i with rfl | rfl <;> rfl
      | main =>
        let e : Fin (bits P.Addr + P.w) ↪ TabReg ⊕ Fin (bits P.Addr + P.w) := Function.Embedding.inr
        change (do
          let _ ← Compact.gateCall e (xorGate (typedTableAnswer (Compact.mainEnc P) (routedAddr (decode P.Addr) (fun _ => false)) t))
          pure ((.inr none : OuterRep P), (⟨t,g,⟨f,h⟩,s,r⟩ : Local P),bs)) = (do
          let _ ← Compact.gateCall e (xorGate (mainFun P t))
          pure ((.inr none : OuterRep P), (⟨t,g,⟨f,h⟩,s,r⟩ : Local P),bs))
        rw [Compact.main_gate_eq]
      | bind =>
        let e : Fin (bits P.Packet + P.wb) ↪ TabReg ⊕ Fin (bits P.Packet + P.wb) := Function.Embedding.inr
        change (do
          let _ ← Compact.gateCall e (xorGate (typedTableAnswer (Compact.bindEnc P) (routedAddr (decode P.Packet) (fun _ => false)) g))
          pure ((.inr none : OuterRep P), (⟨t,g,⟨f,h⟩,s,r⟩ : Local P),bs)) = (do
          let _ ← Compact.gateCall e (xorGate (bindFun P g))
          pure ((.inr none : OuterRep P), (⟨t,g,⟨f,h⟩,s,r⟩ : Local P),bs))
        rw [Compact.bind_gate_eq]
      | first =>
        let e : Fin (bits P.Flight1 + P.wb) ↪ TabReg ⊕ Fin (bits P.Flight1 + P.wb) := Function.Embedding.inr
        change (do
          let _ ← Compact.gateCall e (xorGate (typedTableAnswer (Oracles.firstEnc P) (routedAddr (decode P.Flight1) (fun _ => false)) f))
          pure ((.inr none : OuterRep P), (⟨t,g,⟨f,h⟩,s,r⟩ : Local P),bs)) = (do
          let _ ← Compact.gateCall e (xorGate (onBits (fun K => bitVecEquiv P.wb (f K))))
          pure ((.inr none : OuterRep P), (⟨t,g,⟨f,h⟩,s,r⟩ : Local P),bs))
        rw [Oracles.firstGate]
      | challenge =>
        let e : Fin (bits (Digests P) + bits P.Seed) ↪ TabReg ⊕ Fin (bits (Digests P) + bits P.Seed) := Function.Embedding.inr
        change (do
          let _ ← Compact.gateCall e (xorGate (typedTableAnswer (Oracles.seedEnc P) (routedAddr (decode (Digests P)) (fun _ => false)) h))
          pure ((.inr none : OuterRep P), (⟨t,g,⟨f,h⟩,s,r⟩ : Local P),bs)) = (do
          let _ ← Compact.gateCall e (xorGate (onBits (fun d : Digests P => code P.Seed (h d))))
          pure ((.inr none : OuterRep P), (⟨t,g,⟨f,h⟩,s,r⟩ : Local P),bs))
        rw [Oracles.challengeGate]

theorem exactCompressed {Q R : Type} {L : ℕ → Q → Type} (A : SenderSim.RealAdv P Q R L)
    [Nonempty P.OutSeed] [Nonempty {Δ : P.L // P.π Δ = 1}] [Nonempty P.Salt] [Nonempty P.Offset] [Nonempty P.OutSalt]
    (encS : ProbComp P.EncCoins) (keyS : ProbComp P.KeyCoins) (κ : ℕ) :
    Compact.RunEq (qExecMachine (Compact.idealProtocol P) (SimWorld.attach A (fun _ _ => withCompressed)) κ Finset.univ)
      (qExecMachine (protocol P encS keyS) A κ Finset.univ) := by
  have world : Compact.RunEq (SimWorld.world (withCompressed (P := P)) κ Finset.univ) (joint (P := P) κ) :=
    fun Z ψ => (switchBackend κ Finset.univ Z ψ).trans (tableWorld κ Z ψ)
  intro W Ref α _ _ _ Z ψ
  exact (SimWorld.attach_congr A (fun _ _ => withCompressed) (fun _ _ => machine) κ Finset.univ world Z ψ).trans (exactExecution A encS keyS κ Z ψ)

end QromOT.BatchOT.FS.Both
