import QromOT.Global.Authenticated.Forward
import QromOT.Global.Receiver.IdealSteps

/-! # Hosting the authenticated receiver controller

The stock authenticated execution evaluates the receiver controller with its setup
and ideal OT states shared with the surrounding caller. The one programming request
has the same effective table as the guarded write on the reachable first response.
-/

noncomputable section
namespace QromOT.BatchOT.Global.AuthenticatedForward

open Cslib Cslib.Quantum Cslib.Crypto.Protocols.UC Cslib.Crypto.Protocols.UC.Quantum
open Cslib.Crypto.Protocols.UC.GlobalPort
open Cslib.Crypto.Protocols.UC.ProgrammableRO (Position)
open QromOT.BatchOT QromOT.BatchOTq Compact AuthenticatedLayout

variable {P : Params} {Sid : Type} [Session Sid] [DecidableEq Sid]
variable [Nonempty P.Table] [Nonempty P.Seed]

abbrev StockReg (P : Params) (Sid : Type) [Session Sid] := (ReceiverRuntime.Reg P Sid ⊕ Empty) ⊕ Empty
abbrev SetupState (P : Params) (Sid : Type) := Quantum.ProgrammableRO.State Sid (Value (P := P))

private abbrev belowProtocol (sid : Sid) (k : ℕ) :=
  (((boundProtocol (P := P) sid k {1}).routeCorrupt {1}).shareRight).below
    (ReceiverRuntime.Reg P Sid) (Function.Embedding.refl (StockReg P Sid))

private abbrev belowSetup {W : Type} (k : ℕ) (e : Empty ↪ W) :=
  (nativeSetup P Sid k).below (ReceiverRuntime.Reg P Sid ⊕ Empty)
    (resolve (O := StockReg P Sid) e)

private def liftRuntime (sid : Sid) (q : QOp (ReceiverRuntime.W P Sid) ⊕ (Σ g,
    Sum.elim (NetworkL P) (Inside (Access sid {1}) (LocalL P Sid)) g ↪ ReceiverRuntime.W P Sid)) :=
  ProbOracleComp.simulate (liftNetImportsWithG (n := 2) (In := BatchInput P)
    (Out := OTOutput P.Output) (LP := LP P)
    (NetR := RoutedNetR (OTOutput P.Output) Reply)
    (GSpec := Stamped (Position Sid 2) (LocalR P)))
    (Quantum.GlobalPort.stamp (Access sid {1}) q)

/-- The native composition of the authenticated setup and the wrapped ideal OT. -/
def hostRuntime {W α : Type} (sid : Sid) (k : ℕ) (e : Empty ↪ W)
    (Y : Run P sid {1} α) (ot : BatchState P) (g : SetupState P Sid) :
    ProbOracleComp (ClosedPorts (W ⊕ StockReg P Sid)) (α × (BatchState P × SetupState P Sid)) :=
  ((belowProtocol sid k).comp (belowSetup (P := P) (Sid := Sid) k e)).runFrom
    (ProbOracleComp.simulate (liftRuntime (P := P) sid) Y) (ot, g)

/-- The private command executes one authenticated setup write and keeps the OT state. -/
theorem hostRuntime_install {W : Type} (sid : Sid) (k : ℕ) (e : Empty ↪ W)
    (req : ReceiverWrite.RequestWrite P) (ot : BatchState P) (g : SetupState P Sid) :
    hostRuntime sid k e (install sid req) ot g =
      let r := g.program (.component (⟨sid, none⟩ : Position Sid 2)) (write req)
      pure (r.1, ot, r.2) := by
  rfl

/-- In the first F4 response, the original guarded and authenticated setup
agree on the acknowledgement and the effective table fixed by the new memory. -/
theorem hostRuntime_install_reachable {W : Type} (sid : Sid) (k : ℕ) (e : Empty ↪ W)
    (base : Sid → FixedTables.Tables P) (mem : ReceiverCore.Memory P) (f4 : P.Flight4)
    (ot : BatchState P) (g : SetupState P Sid) (hp : mem.programmed = none)
    (hlookup : g.lookup = readTables (ReceiverIdealSteps.setupOf base sid mem).tables) :
    let r := g.program (.component (⟨sid, none⟩ : Position Sid 2)) (write (f4.1, mem.h))
    hostRuntime sid k e (install sid (f4.1, mem.h)) ot g = pure (true, ot, r.2) ∧
      r.2.lookup = readTables (ReceiverIdealSteps.setupOf base sid
        (ReceiverWriteSource.afterF4 mem f4)).tables := by
  dsimp only
  have hinit := ReceiverIdealSteps.setupOf_initial base sid mem hp
  have h := program_agrees sid (f4.1, mem.h) (ReceiverIdealSteps.setupOf base sid mem)
    g hlookup (by rw [hinit]) (by rw [hinit])
  dsimp only at h
  rw [ReceiverIdealSteps.setupOf_install base sid mem f4 hp] at h
  rw [hostRuntime_install]
  dsimp only
  rw [← h.1]
  exact ⟨rfl, h.2⟩

section Network

variable [Nonempty P.Offset] [Nonempty P.Salt] [Nonempty P.OutSalt]

abbrev stock (sid : Sid) (encS : ProbComp P.EncCoins) (k : ℕ) :=
  qgExecMachine (nativeSetup P Sid) (boundProtocol (P := P) sid)
    (Quantum.GlobalPort.routeAccess (simulator (P := P) sid encS)) k ({1} : Finset (Fin 2))

/-- Each schedule of the actual new simulator runs the checked receiver step with
the authenticated interpreter. The private write law can be used inside this host. -/
theorem stock_host {W : Type} (sid : Sid) (encS : ProbComp P.EncCoins) (k : ℕ)
    (q : ReceiverRuntime.Schedule P) (e : Empty ↪ W)
    (m : ReceiverRuntime.Memory P) (ot : BatchState P) (g : SetupState P Sid) :
    ((((stock sid encS k).host W).handle (.inr ⟨.inl (.inr q), e⟩)).run ((m, ot), g)) =
      (fun ((v, m'), ot', g') => (v, ((m', ot'), g'))) <$>
        hostRuntime sid k e (ProbOracleComp.simulate (redirect sid {1})
          (ReceiverRuntime.step sid encS q m)) ot g := by
  erw [qgExecMachine_host_adv, QMachine.gLiftAdversary_handle_adv]
  simp only [Quantum.GlobalPort.routeAccess, Quantum.GlobalPort.bindAdv,
    Quantum.GlobalPort.bindRight, Quantum.GlobalPort.simulatePorts,
    simulator, StateT.run]
  unfold hostRuntime
  erw [Machine.runFrom_comp]
  repeat' erw [Machine.runFrom_map]
  have mm {A B C : Type} (f : A → B) (g : B → C)
      (p : ProbOracleComp (ClosedPorts (W ⊕ StockReg P Sid)) A) :
      g <$> (f <$> p) = (fun x => g (f x)) <$> p := Functor.map_map _ _ _
  repeat' erw [mm]
  erw [ProbOracleComp.simulate_simulate]
  rfl

end Network

end QromOT.BatchOT.Global.AuthenticatedForward
