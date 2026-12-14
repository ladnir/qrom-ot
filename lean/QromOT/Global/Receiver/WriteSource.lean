import QromOT.Security.OracleSimulation.ReceiverCore
import QromOT.Global.Receiver.Write

/-! # The packet and digest selected by the checked receiver simulator -/

noncomputable section
namespace QromOT.BatchOT.Global.ReceiverWriteSource

open Cslib Cslib.Quantum Cslib.Crypto.Protocols.UC Cslib.Crypto.Protocols.UC.Quantum
open QromOT.BatchOTq QromOT.BatchOTq.Compact
open ReceiverCore (Memory Ports)

variable {P : Params} {V : Type}

/-- The binding write determined by the checked simulator's private state. -/
def pendingWrite (mem : Memory P) : Option (P.Packet × BitVec P.wb) :=
  mem.programmed.map fun pkt => (pkt,mem.h)

/-- The precise state update performed when the checked simulator produces F4. -/
def afterF4 (mem : Memory P) (f4 : P.Flight4) : Memory P :=
  {mem with phase := .wait5, out := some (.f4 f4), programmed := some f4.1}

@[simp] theorem afterF4_digest (mem : Memory P) (f4 : P.Flight4) : (afterF4 mem f4).h = mem.h := rfl

@[simp] theorem afterF4_programmed (mem : Memory P) (f4 : P.Flight4) :
    (afterF4 mem f4).programmed = some f4.1 := rfl

@[simp] theorem afterF4_pendingWrite (mem : Memory P) (f4 : P.Flight4) :
    pendingWrite (afterF4 mem f4) = some (f4.1,mem.h) := rfl

variable [Nonempty P.Table] [Nonempty P.Offset]

/-- F2 advertises the very digest later used by the F3 activation. -/
theorem send_wait1 (encS : ProbComp P.EncCoins) (mem : Memory P) (f1 : P.Flight1)
    (phase : mem.phase = .wait1) :
    ReceiverCore.send (V := V) encS mem (.f1 f1) =
      pure (some (.f2 mem.h), {mem with phase := .wait3 f1, out := some (.f2 mem.h)}) := by
  simp only [ReceiverCore.send, phase]

/-- The actual F3 activation proceeds through the opposite-tag sample and the
existing finite-read program. Its F4 reply carries the packet it records. -/
theorem send_wait3 (encS : ProbComp P.EncCoins) (mem : Memory P) (f1 : P.Flight1) (seed : P.Seed)
    (phase : mem.phase = .wait3 f1) :
    ReceiverCore.send (V := V) encS mem (.f3 seed) = (do
      let opposite ← ProbOracleComp.sample (ProbComp.uniform (P.Check → ZMod 2))
      let f4 ← ProbOracleComp.simulate ReceiverCore.oracle (readReceiverF4 encS mem.r mem.η mem.ξ f1 seed opposite)
      return (some (.f4 f4), afterF4 mem f4)) := by
  simp only [ReceiverCore.send, phase, afterF4]

/-- The receiver simulator's setup-facing continuation. An F4 result reaches
`release` only after the typed packet-digest write returns `true`. Failure
retains the original state, including its delivery cursor and mailboxes. -/
def installThenRelease {ι α : Type} {Spec : ι → Type}
    (install : P.Packet × BitVec P.wb → ProbOracleComp Spec Bool)
    (release : NetR P → Memory P → ProbOracleComp Spec α)
    (reject : Memory P → ProbOracleComp Spec α)
    (before : Memory P) (reply : NetR P) (after : Memory P) : ProbOracleComp Spec α :=
  match reply with
  | some (.f4 _) =>
    match pendingWrite after with
    | none => reject before
    | some req => do
      let ok ← install req
      if ok then release reply after else reject before
  | _ => release reply after

/-- After interpreting the actual F3 activation in any containing interface,
the continuation requests exactly the F4 packet and the F2 digest before it
can release F4. This equality preserves the source sampling and reads. -/
theorem send_wait3_install_then_release {ι α : Type} {Spec : ι → Type}
    (encS : ProbComp P.EncCoins) (mem : Memory P) (f1 : P.Flight1) (seed : P.Seed)
    (phase : mem.phase = .wait3 f1)
    (interpret : (q : QOp V ⊕ (Σ g, ReceiverCore.Lend P g ↪ V)) →
      ProbOracleComp Spec (Ports P V q))
    (install : P.Packet × BitVec P.wb → ProbOracleComp Spec Bool)
    (release : NetR P → Memory P → ProbOracleComp Spec α)
    (reject : Memory P → ProbOracleComp Spec α) :
    (ProbOracleComp.simulate interpret (ReceiverCore.send encS mem (.f3 seed)) >>= fun (reply,after) =>
      installThenRelease install release reject mem reply after) = (do
      let opposite ← ProbOracleComp.sample (ProbComp.uniform (P.Check → ZMod 2))
      let f4 ← ProbOracleComp.simulate interpret
        (ProbOracleComp.simulate ReceiverCore.oracle (readReceiverF4 encS mem.r mem.η mem.ξ f1 seed opposite))
      let ok ← install (f4.1,mem.h)
      if ok then release (some (.f4 f4)) (afterF4 mem f4) else reject mem) := by
  simp only [send_wait3 encS mem f1 seed phase, ProbOracleComp.simulate_bind,
    ProbOracleComp.simulate_sample, ProbOracleComp.simulate_pure, bind_assoc, pure_bind,
    installThenRelease, afterF4_pendingWrite]

/-- The write request runs through the public-only simulator's normal network
imports. The endpoint supplies the SID when it forwards the write to setup. -/
abbrev InstallPorts (P : Params) (a b : ℕ) := QPorts (Empty ⊕ Empty)
  (Sum.elim (Sum.elim (LP P) (fun _ : ReceiverWrite.Back P => Empty)) (Programmable.PublicLend a b))
  (netSpec (RoutedNetQ 2 (BatchInput P) (ReceiverWrite.Back P))
    (RoutedNetR (OTOutput P.Output) ReceiverWrite.Reply) ⊕ₒ Programmable.PublicSpec)

def installViaSimulator (a b κ : ℕ) (C : Finset (Fin 2)) (req : P.Packet × BitVec P.wb) :
    ProbOracleComp (InstallPorts P a b) Bool :=
  Prod.fst <$> ((((ReceiverWrite.simulator (P := P) a b req.1 req.2) κ C).handle ()).run ())

omit [Nonempty P.Table] [Nonempty P.Offset] in
theorem installViaSimulator_query (a b κ : ℕ) (C : Finset (Fin 2)) (req : P.Packet × BitVec P.wb) :
    installViaSimulator a b κ C req = (do
      let r ← ProbOracleComp.query (spec := InstallPorts P a b)
        (.inr ⟨.inl (.inr (.inr req)), (Function.Embedding.ofIsEmpty : Empty ↪ Empty ⊕ Empty)⟩)
      return match r with
        | .inr (.inr ok) => ok
        | _ => false) := by
  rcases req with ⟨pkt,h⟩
  simp only [installViaSimulator, ReceiverWrite.simulator, StateT.run, map_bind, map_pure]
  congr
  funext r
  rcases r with _ | _ | _ <;> rfl

/-- With the actual write activation as callback, the F4 packet and stored
digest are sent to the network backdoor before delivery to the continuation. -/
theorem send_wait3_network_install {α : Type} (a b κ : ℕ) (C : Finset (Fin 2))
    (encS : ProbComp P.EncCoins) (mem : Memory P) (f1 : P.Flight1) (seed : P.Seed)
    (phase : mem.phase = .wait3 f1)
    (interpret : (q : QOp V ⊕ (Σ g, ReceiverCore.Lend P g ↪ V)) →
      ProbOracleComp (InstallPorts P a b) (Ports P V q))
    (release : NetR P → Memory P → ProbOracleComp (InstallPorts P a b) α)
    (reject : Memory P → ProbOracleComp (InstallPorts P a b) α) :
    (ProbOracleComp.simulate interpret (ReceiverCore.send encS mem (.f3 seed)) >>= fun (reply,after) =>
      installThenRelease (installViaSimulator a b κ C) release reject mem reply after) = (do
      let opposite ← ProbOracleComp.sample (ProbComp.uniform (P.Check → ZMod 2))
      let f4 ← ProbOracleComp.simulate interpret
        (ProbOracleComp.simulate ReceiverCore.oracle (readReceiverF4 encS mem.r mem.η mem.ξ f1 seed opposite))
      let r ← ProbOracleComp.query (spec := InstallPorts P a b)
        (.inr ⟨.inl (.inr (.inr (f4.1,mem.h))), (Function.Embedding.ofIsEmpty : Empty ↪ Empty ⊕ Empty)⟩)
      match r with
      | .inr (.inr true) => release (some (.f4 f4)) (afterF4 mem f4)
      | _ => reject mem) := by
  rw [send_wait3_install_then_release encS mem f1 seed phase]
  simp only [installViaSimulator_query, bind_assoc, pure_bind]
  apply bind_congr
  intro opposite
  apply bind_congr
  intro f4
  apply bind_congr
  rintro (_ | _ | ok)
  · rfl
  · rfl
  · cases ok <;> rfl

end QromOT.BatchOT.Global.ReceiverWriteSource
