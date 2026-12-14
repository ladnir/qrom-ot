import EchoOT.BatchOT.Global.PassiveRuntime
import EchoOT.BatchOT.Global.ReceiverPhysicalTrigger

/-! # Physical execution of the uncorrupted simulator on the OT endpoint -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
namespace EchoOT.BatchOT.Global.PassiveRuntime
open Cslib Cslib.Quantum Cslib.Crypto.Protocols.UC Cslib.Crypto.Protocols.UC.Quantum
open EchoOT.BatchOT EchoOT.BatchOTq Compact Programmable SessionRouting ReceiverBasisRead
open EchoOT.BatchOT.Passive EchoOT.BatchOTq.Passive Receiver.Rows GlobalLayout
open ReceiverPhysicalTrigger (StockReg Size scratch run_closedRead_stock)
open ReceiverRuntime (Schedule)
variable {P : Params} {Sid : Type} [Session Sid] [DecidableEq Sid]

def algebraic (sid : Sid) (g : State P Sid) (q : ReceiverPhysicalTrigger.Read P ⊕ OTBackdoor)
    (s : BatchState P) : PMF (Actions P q × BatchState P) :=
  match q with
  | .inl ⟨h,x⟩ => PMF.pure (portAnswer (g.tables sid) h x,s)
  | .inr b => PMF.pure (backdoorStep b s)

private abbrev belowProtocol (sid : Sid) (κ : ℕ) :=
  (((OTEndpoint.endpoint (P := P) (addressBits P Sid) (answerBits P) sid κ ∅).routeCorrupt ∅).shareRight).below
    (Fin (Size P Sid)) (Function.Embedding.refl ((Fin (Size P Sid) ⊕ Empty) ⊕ Empty))

variable [Nonempty P.Table] [Nonempty P.Seed]
private abbrev belowSetup {W : Type} (κ : ℕ) (e : Empty ↪ W) :=
  (canonicalSetup P Sid κ).below (Fin (Size P Sid) ⊕ Empty) (resolve (O := StockReg P Sid) e)

private def liftAction (sid : Sid) (q : ReceiverPhysicalTrigger.Read P ⊕ OTBackdoor) :=
  ProbOracleComp.simulate (fun p =>
    ProbOracleComp.simulate (liftNetImportsWithG (n := 2) (In := BatchInput P) (Out := OTOutput P.Output) (LP := LP P))
      (SetupPorts.includePublic (ControlL := ControlLend P Sid) (ControlSpec := ControlSpec P Sid) p))
    (physical sid q)

private def execCode {W α : Type} (sid : Sid) (κ : ℕ) (e : Empty ↪ W)
    (Y : ProbOracleComp (Actions P) α) (ot : BatchState P) (g : State P Sid) :=
  ((belowProtocol sid κ).comp (belowSetup (P := P) (Sid := Sid) κ e)).runFrom
    (ProbOracleComp.simulate (liftAction sid) Y) (ot,g)

private theorem execRead {W : Type} (sid : Sid) (κ : ℕ) (e : Empty ↪ W)
    (h : HashPort) (x : Word (h.inputBits P)) (ot : BatchState P) (g : State P Sid) :
    execCode sid κ e (ProbOracleComp.query (spec := Actions P) (.inl ⟨h,x⟩)) ot g = (do
      let v ← closedRead (scratch (P := P) (Sid := Sid)) (encode sid h x) (answer (layout P Sid) g)
      pure (nativeWord (Sid := Sid) h v,(ot,g))) := rfl

private theorem execOT {W : Type} (sid : Sid) (κ : ℕ) (e : Empty ↪ W)
    (b : OTBackdoor) (ot : BatchState P) (g : State P Sid) :
    execCode sid κ e (ProbOracleComp.query (spec := Actions P) (.inr b)) ot g =
      pure ((backdoorStep b ot).1,((backdoorStep b ot).2,g)) := by
  cases b <;> rfl

set_option maxHeartbeats 1800000 in
private theorem runCode {W Ref α : Type} [Wires W] [Fintype Ref] [DecidableEq Ref]
    (sid : Sid) (κ : ℕ) (e : Empty ↪ W) (Y : ProbOracleComp (Actions P) α)
    (ot : BatchState P) (g : State P Sid) (ρ : DeviceState (Wires.card W) Ref Unit) :
    ProbOracleComp.runWith (closedHandler (W ⊕ StockReg P Sid)) (execCode sid κ e Y ot g)
      (zeroExtend ρ (Size P Sid)) =
      (ProbOracleComp.runWith (algebraic sid g) Y ot).map
        (fun (v,f) => ((v,(f,g)),zeroExtend ρ (Size P Sid))) := by
  induction Y using ProbOracleComp.induction generalizing ot with
  | pure v =>
    simp only [execCode,ProbOracleComp.simulate_pure,Machine.runFrom_pure,ProbOracleComp.runWith_pure,
      PMF.pure_map]
  | sample_bind n next ih =>
    simp only [execCode,ProbOracleComp.simulate_bind,ProbOracleComp.simulate_sample,
      Machine.runFrom_bind,Machine.runFrom_sample,bind_map_left,ProbOracleComp.runWith_bind,
      ProbOracleComp.runWith_sample,PMF.bind_map,PMF.map_bind]
    exact congrArg (PMF.bind (ProbComp.unifFin n).eval) (funext fun x => ih x ot)
  | query_bind q next ih =>
    have split :
        execCode sid κ e (ProbOracleComp.query q >>= next) ot g = (do
          let (x,(f,g')) ← execCode sid κ e (ProbOracleComp.query q) ot g
          execCode sid κ e (next x) f g') := by
      simp only [execCode,ProbOracleComp.simulate_bind,Machine.runFrom_bind]
      apply bind_congr
      rintro ⟨_,_,_⟩
      rfl
    rw [split,ProbOracleComp.runWith_bind]
    rcases q with ⟨h,x⟩ | b
    · rw [execRead,ProbOracleComp.runWith_bind,run_closedRead_stock]
      simp only [ProbOracleComp.runWith_pure,ProbOracleComp.runWith_bind,ProbOracleComp.runWith_query,
        algebraic,PMF.pure_bind,nativeWord_answer]
      apply ih
    · rw [execOT]
      simp only [ProbOracleComp.runWith_pure,ProbOracleComp.runWith_bind,ProbOracleComp.runWith_query,
        algebraic, PMF.pure_bind]
      exact ih _ _

variable [Nonempty P.OutSeed] [Nonempty {Δ : P.L // P.π Δ = 1}]
  [Nonempty P.Salt] [Nonempty P.Offset] [Nonempty P.OutSalt]
abbrev stock (sid : Sid) (encS : ProbComp P.EncCoins) (H : RowHiding P) (κ : ℕ) :=
  qgExecMachine (canonicalSetup P Sid) (OTEndpoint.endpoint (addressBits P Sid) (answerBits P) sid)
    (SetupPorts.liftAdversary (ControlL := fun _ => ControlLend P Sid) (ControlSpec := ControlSpec P Sid)
      (simulator sid encS H)) κ (∅ : Finset (Fin 2))

private theorem host {W : Type} (sid : Sid) (encS : ProbComp P.EncCoins) (H : RowHiding P)
    (κ : ℕ) (e : Empty ↪ W) (q : Schedule P) (s : Memory H) (ot : BatchState P) (g : State P Sid) :
    ((((stock sid encS H κ).host W).handle (.inr ⟨.inl (.inr q),e⟩)).run ((s,ot),g)) =
      (fun ((v,s'),(f,g')) => (v,((s',f),g'))) <$> execCode sid κ e (step H q s) ot g := by
  unfold execCode
  erw [qgExecMachine_host_adv,QMachine.gLiftAdversary_handle_adv,Machine.runFrom_comp]
  simp only [SetupPorts.liftAdversary,simulator,StateT.run,ProbOracleComp.simulate_simulate]
  repeat' erw [Machine.runFrom_map]
  have mm {A B D : Type} (f : A → B) (j : B → D)
      (p : ProbOracleComp (ClosedPorts (W ⊕ StockReg P Sid)) A) :
      j <$> (f <$> p) = (fun x => j (f x)) <$> p := Functor.map_map _ _ _
  repeat' erw [mm]
  let out := (belowSetup (P := P) (Sid := Sid) κ e).runFrom
    ((belowProtocol sid κ).runFrom (ProbOracleComp.simulate (liftAction sid) (step H q s)) ot) g
  apply congrArg (fun f : (((Option (FS.Message P) × Memory H) × BatchState P) × State P Sid) →
    Option (FS.Message P) × ((Memory H × BatchState P) × State P Sid) => f <$> out)
  funext ⟨⟨⟨_,_⟩,_⟩,_⟩
  rfl

/-- One stock simulator activation, including every scratch read and ideal
OT backdoor call, for an arbitrary entangled caller state. -/
theorem closedSchedule {W Ref : Type} [Wires W] [Fintype Ref] [DecidableEq Ref]
    (sid : Sid) (encS : ProbComp P.EncCoins) (H : RowHiding P) (κ : ℕ)
    (e : Empty ↪ W) (q : Schedule P) (s : Memory H) (ot : BatchState P)
    (g : State P Sid) (ρ : DeviceState (Wires.card W) Ref Unit) :
    QMachine.closedCall (stock sid encS H κ) W Ref (.inr ⟨.inl (.inr q),e⟩)
      (((s,ot),g),zeroExtend ρ (Size P Sid)) =
      (ProbOracleComp.runWith (algebraic sid g) (step H q s) ot).map
        (fun ((v,s'),f) => (v,((s',f),g),zeroExtend ρ (Size P Sid))) := by
  unfold QMachine.closedCall
  erw [host,ProbOracleComp.runWith_map,runCode]
  simp only [PMF.map_comp]
  rfl

end EchoOT.BatchOT.Global.PassiveRuntime
