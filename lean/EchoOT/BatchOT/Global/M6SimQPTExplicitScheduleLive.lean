import EchoOT.BatchOT.Global.M6SimQPTExplicitTraceLive

/-! # Live receiver keys and correction with explicit fallback values -/

noncomputable section
set_option backward.isDefEq.respectTransparency false
namespace EchoOT.BatchOT.Global.M6SimQPTExplicit

open Cslib Cslib.Quantum Cslib.Probability Cslib.Crypto.Protocols.UC Cslib.Crypto.Protocols.UC.Quantum
open EchoOT.BatchOT EchoOT.BatchOTq Compact AuthenticatedLayout GlobalLayout
open ReceiverPhysicalTrigger (StockReg Size)
open ReceiverBasisRead
open AuthenticatedForward (SetupState)
open SessionRouting Programmable M6HonestQPTSparse M6SimQPT Receiver.Glue Receiver.HiddenSpike

variable {P : Params} {Sid W Ref : Type} [Session Sid] [DecidableEq Sid] [Wires W] [Fintype Ref] [DecidableEq Ref]
  [Nonempty P.Table] [Nonempty P.Seed]

theorem receiver_live_first (sid : Sid) (k : ℕ) (e : Empty ↪ W)
    (x : P.Flight1) (ot : BatchState P) (g : SetupState P Sid)
    (ρ : DeviceState (Wires.card W) Ref Unit) :
    evalReceiver sid k e (ReceiverRuntime.readFirst sid x) ot g ρ =
      PMF.pure (((unpack g.lookup sid).first x,(ot,g)),zeroExtend ρ (Size P Sid)) := by
  rw [ReceiverRuntime.readFirst, ← bind_pure_comp, receiver_live_bind, receiver_live_read, PMF.pure_bind]
  dsimp only
  erw [portAnswer_first_decode]
  rfl

theorem receiver_live_sample {α : Type} (sid : Sid) (k : ℕ) (e : Empty ↪ W)
    (u : ProbComp α) (ot : BatchState P) (g : SetupState P Sid)
    (ρ : DeviceState (Wires.card W) Ref Unit) :
    evalReceiver sid k e (ProbOracleComp.sample u) ot g ρ =
      u.eval.map (fun x => ((x,(ot,g)),zeroExtend ρ (Size P Sid))) := by
  unfold evalReceiver receiverHost AuthenticatedForward.hostRuntime
  rw [ProbOracleComp.simulate_sample, ProbOracleComp.simulate_sample, Machine.runFrom_sample]
  rw [ProbOracleComp.runWith_map, ProbOracleComp.runWith_sample, PMF.map_comp]
  rfl

variable [Nonempty P.Offset]

theorem receiver_live_keys (d₁ d₂ : Defaults P) (sid : Sid) (k : ℕ) (e : Empty ↪ W)
    (encS : ProbComp P.EncCoins) (mem : ReceiverCore.Memory P) (K : P.Flight1)
    (ot : BatchState P) (g : SetupState P Sid) (z : DeviceState (Wires.card W) Ref Unit) :
    evalReceiver sid k e (receiverKeys d₁ sid encS mem K) ot g z =
      evalReceiver sid k e (receiverKeys d₂ sid encS mem K) ot g z := by
  unfold receiverKeys
  rw [receiver_live_bind, receiver_live_bind, receiver_live_first, PMF.pure_bind, PMF.pure_bind]
  change evalReceiver sid k e (readChallenge d₁ sid _ >>= _) ot g z =
    evalReceiver sid k e (readChallenge d₂ sid _ >>= _) ot g z
  rw [receiver_live_bind, receiver_live_bind, receiver_live_challenge, receiver_live_challenge,
    PMF.pure_bind, PMF.pure_bind]
  change evalReceiver sid k e (ProbOracleComp.sample (_ : ProbComp (P.Check → ZMod 2)) >>= _) ot g z =
    evalReceiver sid k e (ProbOracleComp.sample (_ : ProbComp (P.Check → ZMod 2)) >>= _) ot g z
  rw [receiver_live_bind, receiver_live_bind, receiver_live_sample,
    PMF.bind_map, PMF.bind_map]
  congr 1
  funext o
  change evalReceiver sid k e (readTape (readMain d₁ sid) _ [] >>= _) ot g z =
    evalReceiver sid k e (readTape (readMain d₂ sid) _ [] >>= _) ot g z
  rw [receiver_live_bind, receiver_live_bind, receiver_live_readTape, receiver_live_readTape,
    PMF.pure_bind, PMF.pure_bind]
  change evalReceiver sid k e (readTape (readMain d₁ sid) _ _ >>= _) ot g z =
    evalReceiver sid k e (readTape (readMain d₂ sid) _ _ >>= _) ot g z
  rw [receiver_live_bind, receiver_live_bind, receiver_live_readTape, receiver_live_readTape,
    PMF.pure_bind, PMF.pure_bind]
  dsimp only
  let T := unpack g.lookup sid
  let seed := T.challenge (T.first K,mem.h)
  have h₁ := receiverF4_trace T.main T.bind d₁.table encS mem.r mem.η mem.ξ K seed o
  have h₂ := receiverF4_trace T.main T.bind d₂.table encS mem.r mem.η mem.ξ K seed o
  have e₁ := congrArg Prod.fst h₁
  have e₂ := congrArg Prod.fst h₂
  dsimp only at e₁ e₂ h₁ h₂
  erw [h₁,h₂,e₁,e₂]
omit [Nonempty P.Offset] in
theorem receiver_live_ideal (sid : Sid) (k : ℕ) (e : Empty ↪ W) (q : Receiver.Sim.FQ P)
    (ot : BatchState P) (g : SetupState P Sid) (z : DeviceState (Wires.card W) Ref Unit) :
    evalReceiver sid k e (ReceiverRuntime.callIdeal (Sid := Sid) q) ot g z =
      let r := ReceiverIdeal.idealStep q ot
      PMF.pure ((r.1,r.2,g),zeroExtend z (Size P Sid)) := by
  have h : receiverHost sid k e (ReceiverRuntime.callIdeal (Sid := Sid) q) ot g =
        let r := ReceiverIdeal.idealStep q ot
        pure (r.1,r.2,g) := by
    rcases q with ⟨i,x⟩ | q
    · rcases fin_two_cases i with rfl | rfl <;> cases x <;> rfl
    · cases q <;> rfl
  unfold evalReceiver
  rw [h,ProbOracleComp.runWith_pure]

omit [Nonempty P.Offset] in
theorem receiver_live_correction (d₁ d₂ : Defaults P) (sid : Sid) (k : ℕ) (e : Empty ↪ W)
    (mem : ReceiverCore.Memory P) (f5 : P.Flight5)
    (ot : BatchState P) (g : SetupState P Sid) (z : DeviceState (Wires.card W) Ref Unit) :
    evalReceiver sid k e (receiverCorrection d₁ sid mem f5) ot g z =
      evalReceiver sid k e (receiverCorrection d₂ sid mem f5) ot g z := by
  unfold receiverCorrection
  rw [receiver_live_bind, receiver_live_bind, receiver_live_ideal,
    PMF.pure_bind, PMF.pure_bind]
  dsimp only
  split <;> rename_i hr
  · change evalReceiver sid k e (ReceiverRuntime.callIdeal _ >>= _) _ _ z =
      evalReceiver sid k e (ReceiverRuntime.callIdeal _ >>= _) _ _ z
    rw [receiver_live_bind, receiver_live_bind, receiver_live_ideal,
      PMF.pure_bind, PMF.pure_bind]
    change evalReceiver sid k e (ReceiverRuntime.callIdeal _ >>= _) _ _ z =
      evalReceiver sid k e (ReceiverRuntime.callIdeal _ >>= _) _ _ z
    rw [receiver_live_bind, receiver_live_bind, receiver_live_ideal,
      PMF.pure_bind, PMF.pure_bind]
    change evalReceiver sid k e (ReceiverRuntime.callIdeal _ >>= _) _ _ z =
      evalReceiver sid k e (ReceiverRuntime.callIdeal _ >>= _) _ _ z
    rw [receiver_live_bind, receiver_live_bind, receiver_live_ideal,
      PMF.pure_bind, PMF.pure_bind]
    dsimp only
    split <;> rename_i he
    · change evalReceiver sid k e (readTape (readMain d₁ sid) _ [] >>= _) _ g z =
        evalReceiver sid k e (readTape (readMain d₂ sid) _ [] >>= _) _ g z
      rw [receiver_live_bind, receiver_live_bind, receiver_live_readTape, receiver_live_readTape,
        PMF.pure_bind, PMF.pure_bind]
      dsimp only
      unfold correctionPayload
      rw [receiverF6_trace (Hb := (unpack g.lookup sid).bind) (d := d₁.table),
        receiverF6_trace (Hb := (unpack g.lookup sid).bind) (d := d₂.table)]
    · rfl
  · rfl
omit [Nonempty P.Offset] in
theorem receiver_live_map {α β : Type} (sid : Sid) (k : ℕ) (e : Empty ↪ W)
    (f : α → β) (Y : ReceiverRuntime.Runtime P Sid α)
    (ot : BatchState P) (g : SetupState P Sid) (z : DeviceState (Wires.card W) Ref Unit) :
    evalReceiver sid k e (f <$> Y) ot g z =
      (evalReceiver sid k e Y ot g z).map (fun ((x,ot',g'),z') => ((f x,ot',g'),z')) := by
  unfold evalReceiver receiverHost AuthenticatedForward.hostRuntime
  rw [ProbOracleComp.simulate_map,ProbOracleComp.simulate_map,Machine.runFrom_map,
    ProbOracleComp.runWith_map]
  rfl

theorem receiver_live_schedule_eq (d : Defaults P) (sid : Sid) (k : ℕ) (e : Empty ↪ W)
    (encS : ProbComp P.EncCoins) (q : ReceiverRuntime.Schedule P) (s : ReceiverRuntime.Memory P)
    (ot : BatchState P) (g : SetupState P Sid) (z : DeviceState (Wires.card W) Ref Unit) :
    evalReceiver sid k e (receiverSchedule d sid encS q s) ot g z =
      evalReceiver sid k e (ReceiverRuntime.step sid encS q s) ot g z := by
  rw [← receiverSchedule_chosen sid encS q s]
  unfold receiverSchedule
  cases receiverPlan q s with
  | quiet r => rfl
  | keys K inbox =>
    unfold runReceiver
    rw [receiver_live_map,receiver_live_map,receiver_live_keys d chosenDefaults]
  | correction f5 inbox =>
    unfold runReceiver
    rw [receiver_live_map,receiver_live_map,receiver_live_correction d chosenDefaults]
end EchoOT.BatchOT.Global.M6SimQPTExplicit
