import QromOT.Global.Oracle.Programmable
import QromOT.Global.Oracle.SetupPortsScope
import QromOT.Protocol.Interactive.Ideal

/-! # The corrupt-receiver packet-digest write

The setup-facing endpoint owns its SID. Its two ordinary OT ports use the
batch functionality's original transitions. The programming backdoor carries
only a packet and its digest. A simulator activation requests the write from
this endpoint through its network port. The environment can schedule that
activation, but supplies neither the packet nor the digest.
-/
noncomputable section
namespace QromOT.BatchOT.Global.ReceiverWrite

open Cslib Cslib.Quantum Cslib.Crypto.Protocols.UC Cslib.Crypto.Protocols.UC.Quantum
open QromOT.BatchOTq Programmable

abbrev Back (P : Params) := OTBackdoor ⊕ (P.Packet × BitVec P.wb)
abbrev Reply := OTBackdoorReply ⊕ Bool
abbrev ClassicalL (ι : Type) (_ : ℕ) (_ : ι) := Empty

variable {P : Params} {Sid : Type}
abbrev RequestWrite (P : Params) := P.Packet × BitVec P.wb

/-- The authenticated route supplies the SID and the type of write. -/
def scope (sid : Sid) (p : RequestWrite P) : Control P Sid :=
  .installFresh sid (.receiver p.1 p.2)

/-- Inside one activation, check the corruption set, register this endpoint's
SID, and submit the simulator's digest. The setup enforces single use. -/
def localEndpoint (a b : ℕ) :
    QGlobalProtocol 2 (BatchInput P) (OTOutput P.Output) (Back P) Reply
      (fun _ => Sum.elim (PublicLend a b) (fun _ : RequestWrite P => Empty))
      (PublicSpec ⊕ₒ fun _ : RequestWrite P => Bool) (fun _ => Empty) (fun _ => LP P)
      (ClassicalL (Back P)) :=
  fun _ C => {
    State := BatchState P
    init := pure {}
    handle
      | .inl (i,x) => fun st => pure (inputStep i x st)
      | .inr (.inl q) => fun st => pure (Sum.inl (backdoorStep q st).1, (backdoorStep q st).2)
      | .inr (.inr (pkt,h)) => fun st => do
        if C = {1} then
          let written ← ProbOracleComp.query (.inr ⟨.inr (pkt,h),
            (Function.Embedding.ofIsEmpty : Empty ↪ Empty ⊕ Empty)⟩)
          return (Sum.inr written,st)
        return (Sum.inr false,st) }

def endpoint (a b : ℕ) (sid : Sid) :
    QGlobalProtocol 2 (BatchInput P) (OTOutput P.Output) (Back P) Reply
      (fun _ => Lend P Sid a b) (Spec P Sid) (fun _ => Empty) (fun _ => LP P)
      (ClassicalL (Back P)) :=
  SetupPorts.scopeProtocol (ControlL := fun _ => ControlLend P Sid)
    (ControlSpec := ControlSpec P Sid) (scope sid) (localEndpoint a b)

/-- No activation can issue a control call outside this SID's receiver-write port. -/
theorem endpoint_scoped (a b : ℕ) (sid : Sid) (κ : ℕ) (C : Finset (Fin 2))
    (q : (Fin 2 × BatchInput P) ⊕ Back P) (s : BatchState P) :
    OracleComp.IsCostBounded (SetupPorts.outsideControlCost (scope (P := P) sid))
      (((endpoint a b sid κ C).handle q).run s) 0 :=
  SetupPorts.scopeProtocol_zero_outside (ControlL := fun _ => ControlLend P Sid)
    (ControlSpec := ControlSpec P Sid) (scope sid) (localEndpoint a b) κ C q s

/-- The programming activation of the receiver simulator, parameterized by the
packet and digest in its private continuation. Its own global setup access is public. -/
def simulator (a b : ℕ) (pkt : P.Packet) (h : BitVec P.wb) :
    QGlobalExecAdversary 2 (BatchInput P) (OTOutput P.Output) (Back P) Reply Unit Bool
      (fun _ => PublicLend a b) PublicSpec (fun _ => LP P) (ClassicalL (Back P)) (ClassicalL Unit) where
  Reg _ := Empty
  machine _ _ := {
    State := Unit
    init := pure ()
    handle := fun _ _ => do
      let r ← ProbOracleComp.query
        (spec := QPorts (Empty ⊕ Empty)
          (Sum.elim (Sum.elim (LP P) (fun _ : Back P => Empty)) (PublicLend a b))
          (netSpec (RoutedNetQ 2 (BatchInput P) (Back P)) (RoutedNetR (OTOutput P.Output) Reply)
            ⊕ₒ PublicSpec))
        (.inr ⟨.inl (.inr (.inr (pkt,h))), (Function.Embedding.ofIsEmpty : Empty ↪ Empty ⊕ Empty)⟩)
      return (match r with | .inr (.inr ok) => ok | _ => false, ()) }

abbrev fullSimulator (a b : ℕ) (pkt : P.Packet) (h : BitVec P.wb) :=
  SetupPorts.liftAdversary (ControlSpec := ControlSpec P Sid)
    (ControlL := fun _ => ControlLend P Sid) (simulator (P:=P) a b pkt h)

/-- Every ordinary party activation is the original batch OT input step. -/
theorem endpoint_input (a b : ℕ) (sid : Sid) (κ : ℕ) (C : Finset (Fin 2))
    (i : Fin 2) (x : BatchInput P) (s : BatchState P) :
    (((endpoint (P:=P) a b sid κ C).handle (.inl (i,x))).run s) =
      pure (inputStep i x s) := rfl

/-- The original scheduling commands preserve their replies and state transitions. -/
theorem endpoint_schedule (a b : ℕ) (sid : Sid) (κ : ℕ) (C : Finset (Fin 2))
    (q : OTBackdoor) (s : BatchState P) :
    (((endpoint (P:=P) a b sid κ C).handle (.inr (.inl q))).run s) =
      pure (Sum.inl (backdoorStep q s).1, (backdoorStep q s).2) := rfl

theorem reject_wrong_corruption (a b : ℕ) (sid : Sid) (C : Finset (Fin 2))
    (hc : C ≠ {1}) (κ : ℕ) (pkt : P.Packet) (h : BitVec P.wb) (s : BatchState P) :
    (((endpoint (P:=P) a b sid κ C).handle (.inr (.inr (pkt,h)))).run s) =
      pure (Sum.inr false,s) := by
  simp [endpoint, SetupPorts.scopeProtocol, localEndpoint, StateT.run,hc]
  rfl

open FourPort FixedTables
variable [DecidableEq Sid] {a b : ℕ}

/-- The stock global host executes the simulator, the trusted endpoint, and the
same global resource, in that order, inside a single network activation. -/
theorem host_install {W : Type} (L : Layout P Sid a b) (sample : ProbComp (Sid → Tables P))
    (sid : Sid) (pkt : P.Packet) (h : BitVec P.wb) (κ : ℕ) (e : Empty ↪ W)
    (s : BatchState P) (g : State P Sid) (fresh : g.registered sid = none)
    (unused : g.spent sid = false) :
    (((qgExecMachine (fun _ => resource L sample) (endpoint a b sid)
      (fullSimulator a b pkt h) κ {1}).host W).handle (.inr ⟨.inl (.inr ()),e⟩)).run
        (((),s),g) =
      pure (true,(((),s),(program (register g sid .receiver).2 sid (.receiver pkt h)).2)) := by
  calc
    _ = pure ((installFresh g sid (.receiver pkt h)).1,
        (((),s),(installFresh g sid (.receiver pkt h)).2)) := by
          erw [qgExecMachine_host_adv]
          rfl
    _ = _ := by
      rw [installFresh_success g sid (.receiver pkt h) fresh unused]
      rfl

end QromOT.BatchOT.Global.ReceiverWrite
