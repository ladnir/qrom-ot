import EchoOT.BatchOT.Global.ReceiverWrite

/-! # The ideal batch OT endpoint in the shared programmable oracle model

Party inputs and delivery use the original OT transitions. The endpoint fixes
the SID; a singleton corruption authorizes only its corresponding write type.
The global resource enforces one successful installation per SID.
-/
noncomputable section
namespace EchoOT.BatchOT.Global.OTEndpoint
open Cslib Cslib.Quantum Cslib.Crypto.Protocols.UC Cslib.Crypto.Protocols.UC.Quantum
open EchoOT.BatchOTq Programmable

abbrev Back (P : Params) := OTBackdoor ⊕ Batch P
abbrev Reply := OTBackdoorReply ⊕ Bool
variable {P : Params} {Sid : Type}

def principal : Role → Fin 2 | .sender => 0 | .receiver => 1

def localEndpoint (a b : ℕ) :
    QGlobalProtocol 2 (BatchInput P) (OTOutput P.Output) (Back P) Reply
      (fun _ => Sum.elim (PublicLend a b) (fun _ : Batch P => Empty))
      (PublicSpec ⊕ₒ fun _ : Batch P => Bool) (fun _ => Empty) (fun _ => LP P)
      (ReceiverWrite.ClassicalL (Back P)) :=
  fun _ C => {
    State := BatchState P
    init := pure {}
    handle
      | .inl (i,x) => fun st => pure (inputStep i x st)
      | .inr (.inl q) => fun st => pure (Sum.inl (backdoorStep q st).1,(backdoorStep q st).2)
      | .inr (.inr d) => fun st => do
        if C = {principal d.role} then
          let ok ← ProbOracleComp.query (.inr ⟨.inr d,(Function.Embedding.ofIsEmpty : Empty ↪ Empty ⊕ Empty)⟩)
          return (.inr ok,st)
        return (.inr false,st) }

def endpoint (a b : ℕ) (sid : Sid) :
    QGlobalProtocol 2 (BatchInput P) (OTOutput P.Output) (Back P) Reply
      (fun _ => Lend P Sid a b) (Spec P Sid) (fun _ => Empty) (fun _ => LP P)
      (ReceiverWrite.ClassicalL (Back P)) :=
  SetupPorts.scopeProtocol (ControlL := fun _ => ControlLend P Sid) (ControlSpec := ControlSpec P Sid)
    (Control.installFresh sid) (localEndpoint a b)

/-- Even malformed or repeated calls cannot request control over another SID. -/
theorem endpoint_scoped (a b : ℕ) (sid : Sid) (κ : ℕ) (C : Finset (Fin 2))
    (q : (Fin 2 × BatchInput P) ⊕ Back P) (s : BatchState P) :
    OracleComp.IsCostBounded (SetupPorts.outsideControlCost (Control.installFresh (P := P) sid))
      (((endpoint a b sid κ C).handle q).run s) 0 :=
  SetupPorts.scopeProtocol_zero_outside (ControlL := fun _ => ControlLend P Sid)
    (ControlSpec := ControlSpec P Sid) (Control.installFresh sid) (localEndpoint a b) κ C q s

theorem reject (a b : ℕ) (sid : Sid) (κ : ℕ) (C : Finset (Fin 2)) (d : Batch P)
    (h : C ≠ {principal d.role}) (s : BatchState P) :
    (((endpoint a b sid κ C).handle (.inr (.inr d))).run s) = pure (Sum.inr false,s) := by
  simp [endpoint,SetupPorts.scopeProtocol,localEndpoint,StateT.run,h]
  rfl

theorem install (a b : ℕ) (sid : Sid) (κ : ℕ) (d : Batch P) (s : BatchState P) :
    (((endpoint a b sid κ {principal d.role}).handle (.inr (.inr d))).run s) = (do
      let ok ← ProbOracleComp.query (.inr ⟨.inr (Control.installFresh sid d),
        (Function.Embedding.ofIsEmpty : Empty ↪ Empty ⊕ Empty)⟩)
      pure (Sum.inr ok,s)) := by
  simp [endpoint,SetupPorts.scopeProtocol,localEndpoint,StateT.run]
  erw [ProbOracleComp.simulate_bind,ProbOracleComp.simulate_query]
  rfl

def receiverBack : ReceiverWrite.Back P → Back P
  | .inl q => .inl q
  | .inr (p,h) => .inr (.receiver p h)

/-- All old receiver activations are preserved, including the refusal rules
at corruption sets other than the singleton receiver. -/
theorem receiver_back (a b : ℕ) (sid : Sid) (κ : ℕ) (C : Finset (Fin 2))
    (q : ReceiverWrite.Back P) (s : BatchState P) :
    (((endpoint a b sid κ C).handle (.inr (receiverBack q))).run s) =
      (((ReceiverWrite.endpoint a b sid κ C).handle (.inr q)).run s) := by
  rcases q with q | ⟨p,h⟩
  · rfl
  · by_cases hc : C = {1} <;>
      simp [endpoint,ReceiverWrite.endpoint,SetupPorts.scopeProtocol,localEndpoint,
        ReceiverWrite.localEndpoint,receiverBack,principal,Batch.role,StateT.run,hc,ReceiverWrite.scope] <;> rfl

end EchoOT.BatchOT.Global.OTEndpoint
