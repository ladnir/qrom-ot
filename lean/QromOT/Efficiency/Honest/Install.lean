import QromOT.Efficiency.Honest.Atomic
import QromOT.Efficiency.Execution.Real

/-! # Installing the real reads in the authenticated setup frame -/

noncomputable section
set_option backward.isDefEq.respectTransparency false
namespace QromOT.BatchOT.Global.HonestQPTInstall

open Cslib Cslib.Quantum Cslib.Probability Cslib.Crypto.Protocols.UC Cslib.Crypto.Protocols.UC.Quantum
open Cslib.Crypto.Protocols.UC.GlobalPort (Inside Stamped)
open Cslib.Crypto.Protocols.UC.ProgrammableRO (Position)
open Cslib.Crypto.Protocols.UC.Quantum.ProgrammableRO (held)
open QromOT.BatchOTq AuthenticatedLayout CertifiedSimLower BasisGates

variable {P : Params} {Sid V : Type} [Session Sid]

abbrev Scope (P : Params) (sid : Sid) (k : ℕ) := QPorts V
  (Inside (held sid 2) (SetupL P Sid k)) (Inside (held sid 2) (SetupR P))

def route (sid : Sid) (i : Fin 2) (k : ℕ) :
    (q : QOp V ⊕ (Σ g : Programmable.Public, ReceiverReal.SetupL P Sid k g ↪ V)) →
      ProbOracleComp (Scope (V := V) P sid k)
        (QPorts V (ReceiverReal.SetupL P Sid k) Programmable.PublicSpec q)
  | .inl op => ProbOracleComp.query (spec := Scope (V := V) P sid k) (.inl op)
  | .inr ⟨.eval, e⟩ => ProbOracleComp.query (spec := Scope (V := V) P sid k) (.inr ⟨(⟨⟨sid,some i⟩,rfl⟩,.eval),e⟩)

private theorem component_emit (sid : Sid) (k n : ℕ) (e : Fin n ↪ V) (l : List (Fin n)) :
    ProbOracleComp.simulate (Quantum.GlobalPort.component (B := SetupR P) (L := SetupL P Sid k)
      (held sid 2)) (emit (L := Inside (held sid 2) (SetupL P Sid k))
        (I := Inside (held sid 2) (SetupR P)) e l) =
    emit (L := Stamped (Position Sid 2) (SetupL P Sid k))
      (I := Stamped (Position Sid 2) (SetupR P)) e l := by
  induction l with
  | nil => rfl
  | cons a l ih =>
    unfold Quantum.GlobalPort.component at ih
    simp only [emit, ProbOracleComp.simulate_bind, ProbOracleComp.simulate_query,
      Quantum.GlobalPort.component, Quantum.GlobalPort.reindex, ih]

/-- Component installation commutes with lowering because it changes only the
origin of setup imports. The X operations emitted by a constant load retain
their exact wire positions. -/
theorem component_lower (sid : Sid) (k : ℕ) {α : Type}
    (Y : ProbOracleComp (Scope (V := V) P sid k) α) :
    ProbOracleComp.simulate (Quantum.GlobalPort.component (B := SetupR P) (L := SetupL P Sid k)
      (held sid 2)) (ProbOracleComp.simulate (replace load) Y) =
    ProbOracleComp.simulate (replace load) (ProbOracleComp.simulate (Quantum.GlobalPort.component
      (B := SetupR P) (L := SetupL P Sid k) (held sid 2)) Y) := by
  rw [ProbOracleComp.simulate_simulate, ProbOracleComp.simulate_simulate]
  apply congrArg (fun f => ProbOracleComp.simulate f Y)
  funext q
  rcases q with ⟨n,e,a⟩ | ⟨r,e⟩
  · rcases a with U | _
    · rw [Quantum.GlobalPort.component, Quantum.GlobalPort.reindex, ProbOracleComp.simulate_query]
      simp only [replace]
      split
      · exact component_emit sid k n e _
      · rw [ProbOracleComp.simulate_query]
        rfl
    · rfl
  · rfl


section Atomic

open SessionRouting
variable {Lend : Type}

/-- Installed physical reads are literally the stamped atomic instruction
sequence. The subtype proof used for the reservation leaves no word residue. -/
theorem installed_physicalRead (sid : Sid) (i : Fin 2) (k : ℕ) (g : HashPort)
    (x : Word (g.inputBits P)) :
    ProbOracleComp.simulate (Quantum.GlobalPort.component (B := SetupR P) (L := SetupL P Sid k)
        (held sid 2)) (ProbOracleComp.simulate (route sid i k)
          (ReceiverReal.physicalRead (Lend := Lend) sid g x)) =
      HonestQPTAtomic.read (Lend := Lend) sid i g x := by
  unfold ReceiverReal.physicalRead HonestQPTAtomic.read ReceiverBasisRead.readWord
  simp only [ProbOracleComp.simulate_map, ProbOracleComp.simulate_bind, ProbOracleComp.simulate_query,
    ProbOracleComp.simulate_pure, route, Quantum.GlobalPort.component, Quantum.GlobalPort.reindex]
  rfl

def installedInterpret (sid : Sid) (i : Fin 2) :
    (q : ReceiverPhysicalTrigger.Action P) →
      ProbOracleComp (QPorts (ReceiverReal.Reg P Sid ⊕ Lend)
        (Stamped (Position Sid 2) (SetupL P Sid 0)) (Stamped (Position Sid 2) (SetupR P)))
        (ReceiverPhysicalTrigger.ActionSpec P q)
  | .inl ⟨g,x⟩ => HonestQPTAtomic.read sid i g x
  | .inr _ => pure false

/-- Install and lower each primitive call of the actual five-flight code in
its original continuation, independently of the schedule's later replies. -/
theorem installed_source (sid : Sid) (i : Fin 2) (k : ℕ) {α : Type}
    (code : ReceiverHonestProgram.Code P α) :
    ProbOracleComp.simulate (Quantum.GlobalPort.component (B := SetupR P) (L := SetupL P Sid k)
      (held sid 2)) (ProbOracleComp.simulate (replace load)
        (ProbOracleComp.simulate (route sid i k)
          (ProbOracleComp.simulate (ReceiverReal.interpret (Lend := Lend) sid) code))) =
    ProbOracleComp.simulate
      (fun q => ProbOracleComp.simulate (replace load) (installedInterpret (Lend := Lend) sid i q)) code := by
  rw [component_lower]
  simp only [ProbOracleComp.simulate_simulate]
  apply congrArg (fun f => ProbOracleComp.simulate f code)
  funext q
  rcases q with ⟨g,x⟩ | q
  · rw [← ProbOracleComp.simulate_simulate, ← ProbOracleComp.simulate_simulate]
    exact congrArg (ProbOracleComp.simulate (replace load)) (installed_physicalRead (Lend := Lend) sid i k g x)
  · rfl

end Atomic



section Endpoint

open QromOT.BatchOT ReceiverRuntime

variable [Nonempty P.Table] [Nonempty P.Seed] [Nonempty P.OutSeed]
  [Nonempty {Δ : P.L // P.π Δ = 1}] [Nonempty P.Salt] [Nonempty P.Offset] [Nonempty P.OutSalt]

def activeParty : (Fin 2 × BatchInput P) ⊕ Schedule P → Fin 2
  | .inl (i,_) => i
  | .inr (.deliver i) => i
  | .inr (.inject i _) => i+1
  | .inr (.read i) => i

/-- Connect an actual real activation to its source program. Installation
attributes injection reads to the recipient, exactly as the deployed handler. -/
theorem activation_of_source (sid : Sid) (encS : ProbComp P.EncCoins) (keyS : ProbComp P.KeyCoins)
    (k : ℕ) (C : Finset (Fin 2)) (q) (s : (OTReal.protocol sid encS keyS k C).State)
    (code : ReceiverHonestProgram.Code P
      (protocolSpec 2 (BatchInput P) (OTOutput P.Output) (Schedule P) (Option (FS.Message P)) q ×
        (OTReal.protocol sid encS keyS k C).State))
    (hs : ((OTReal.protocol sid encS keyS k C).handle q).run s =
      ProbOracleComp.simulate (ReceiverReal.interpret sid) code) :
    (((Quantum.GlobalPort.bindTarget (CertifiedReal.protocol sid encS keyS)) k C).handle q).run s =
      ProbOracleComp.simulate (fun x => ProbOracleComp.simulate (replace load)
        (installedInterpret sid (activeParty q) x)) code := by
  have hr : (((Quantum.GlobalPort.bindTarget (CertifiedReal.protocol sid encS keyS)) k C).handle q).run s =
      ProbOracleComp.simulate
        (Quantum.GlobalPort.component (B := SetupR P) (L := SetupL P Sid k) (held sid 2))
        (ProbOracleComp.simulate (replace load) (ProbOracleComp.simulate (route sid (activeParty q) k)
          (((OTReal.protocol sid encS keyS k C).handle q).run s))) := by
    unfold Quantum.GlobalPort.bindTarget CertifiedReal.protocol CertifiedRealElementary.protocol
      CertifiedSimLowerController.machine AuthenticatedReal.protocol
    dsimp only [StateT.run, Quantum.GlobalPort.bindPort, Quantum.GlobalPort.simulatePorts,
      Quantum.GlobalPort.component]
    rcases q with ⟨i,x⟩ | q
    · congr 3
      funext a
      rcases a with _ | ⟨_ | _,_⟩ <;> rfl
    · cases q <;> congr 3
      all_goals
        funext a
        rcases a with _ | ⟨_ | _,_⟩ <;> rfl
  rw [hr, hs]
  exact installed_source sid (activeParty q) k code


/-- Derive the source program for every native activation. This includes the
sender-only execution at C={1}, typed inputs and polls in every other branch,
and network deliveries, reads and injections. -/
theorem activation_has_source (sid : Sid) (encS : ProbComp P.EncCoins) (keyS : ProbComp P.KeyCoins)
    (k : ℕ) (C : Finset (Fin 2)) (q) (s : (OTReal.protocol sid encS keyS k C).State) :
    ∃ code : ReceiverHonestProgram.Code P
      (protocolSpec 2 (BatchInput P) (OTOutput P.Output) (Schedule P) (Option (FS.Message P)) q ×
        (OTReal.protocol sid encS keyS k C).State),
      ((OTReal.protocol sid encS keyS k C).handle q).run s =
        ProbOracleComp.simulate (ReceiverReal.interpret sid) code := by
  revert s
  let motive (M : QMachine (ReceiverReal.Reg P Sid) (ReceiverReal.SetupL P Sid k)
      Programmable.PublicSpec (Sum.elim (ReceiverReal.PL P k) (ReceiverReal.NL P k))
      (protocolSpec 2 (BatchInput P) (OTOutput P.Output) (Schedule P) (Option (FS.Message P)))) :=
    ∀ s : M.State, ∃ code : ReceiverHonestProgram.Code P (_ × M.State),
      (M.handle q).run s = ProbOracleComp.simulate (ReceiverReal.interpret sid) code
  change motive (OTReal.protocol sid encS keyS k C)
  by_cases h : C = {1}
  · subst C
    rw [OTReal.receiver_machine]
    intro s
    rcases q with ⟨i,x⟩ | q
    · exact ⟨pure _,rfl⟩
    · refine ⟨ReceiverReal.schedule (Classical.choice ‹Nonempty P.Table›) q s,?_⟩
      simp [ReceiverReal.protocol, StateT.run]
  · unfold OTReal.protocol
    rw [ite_eq_right h]
    intro s
    rcases q with ⟨i,x⟩ | q
    · exact ⟨pure _,rfl⟩
    · exact ⟨OTReal.network C (Classical.choice ‹Nonempty P.Table›) q s,rfl⟩


end Endpoint


end QromOT.BatchOT.Global.HonestQPTInstall
