import QromOT.Efficiency.Reduction.Direct
import QromOT.Global.Receiver.WideRun
import QromOT.Global.Receiver.HybridSource

namespace QromOT.BatchOT.Global.CertifiedFixed
open Cslib Cslib.Quantum Cslib.Crypto.Protocols.UC Cslib.Crypto.Protocols.UC.Quantum
open QromOT.BatchOTq QromOT.BatchOT.FS QromOT.BatchOT.FS.KeyMemory
open AuthenticatedLayout AuthReceiverReplay SessionRouting CertifiedHash NativeSequence

set_option backward.isDefEq.respectTransparency false

variable {P : Params} {Sid W Ref σ : Type} [Session Sid] [DecidableEq Sid]
  [Wires W] [Fintype Ref] [DecidableEq Ref] {s : ℕ}

/-- The raw evaluator replaces the entire wide schedule under the four
individual seeded hash-action obligations. The target main table already
includes the exact first-flight patch. -/
theorem directBase_wide_eval (sidCode : Sid ↪ BitString s) (C : Codecs P)
    (sid : Sid) {k : Bool → ℕ} (seeds : DomainSeed sidCode C k)
    (ch : CorruptSender.Lattice.Challenge P) (d : Coins P) (ghost : FS.State P)
    (H : ReceiverWide.NativeHandler P W Ref σ) (x : σ) (e : Scratch P Sid ↪ W)
    (ρ : DeviceState (Wires.card W) Ref Unit) :
    let base := unpack (ForeignSeed.table (foreign sidCode C) (foreignSeedOf sidCode C seeds))
    let st := ReceiverHybridSource.readTables ghost (directTables sidCode C sid seeds ch d sid)
    let R := PhysicalRouting.routing (GlobalLayout.layout P Sid) sid
      (Programmable.answer (GlobalLayout.layout P Sid) {tables := base})
    (∀ (op : QOp (ReceiverWide.Register P W)) ρ, H (.inl op) (x,ρ) =
      (closedHandler (ReceiverWide.Register P W) (.inl op) ρ).map (fun (v,r) => (v,(x,r)))) →
    (∀ h ρ, H (ReceiverWide.routedHash R e h) (x,ρ) =
      (closedHandler (ReceiverWide.Register P W)
        (.inl ((nativeOp R st h).op.map (ReceiverWide.placement e))) ρ).map
        (fun (_,r) => (Sum.inr none,(x,r)))) →
    ProbOracleComp.runWith H
      (ReceiverWide.wideQuery (GlobalLayout.layout P Sid) sid
        (Programmable.answer (GlobalLayout.layout P Sid) {tables := base}) e)
      (x, ReceiverWide.prepare (P := P) ρ) =
    PMF.pure ((), (x, ReceiverWide.prepare (P := P)
      (ρ.evolve (place (ReceiverWide.pubPos e) (xorGate (directBase sidCode C sid seeds ch d)))))) := by
  intro base st R hd hh
  let now : Programmable.State P Sid := {tables := directTables sidCode C sid seeds ch d}
  have ht : FixedTables.ofState st = now.tables sid := rfl
  have hf : ∀ j, j ≠ sid → now.tables j = base j := by
    intro j hj
    simp [now, directTables, Function.update_of_ne hj]
    rfl
  exact ReceiverWide.run_wideQuery H x st e (GlobalLayout.layout P Sid) sid
    {tables := base} now ht hf hd hh ρ

/-- The original wide base eval followed by the replay cache gate is one XOR
of the current raw answer, on any joint state of the public wires. -/
theorem directReply_evolve (sidCode : Sid ↪ BitString s) (C : Codecs P)
    (sid : Sid) {k : Bool → ℕ} (seeds : DomainSeed sidCode C k)
    (ch : CorruptSender.Lattice.Challenge P) (st : DirectState P Sid)
    {m : ℕ} (e : Scratch P Sid ↪ Fin m) (ρ : DeviceState m Ref Unit) :
    (ρ.evolve (place e (xorGate (directBase sidCode C sid seeds ch st.1.1)))).evolve
      (place e (xorGate (correction st.2))) =
      ρ.evolve (place e (xorGate (directReply sidCode C sid seeds ch st))) :=
  evolve_replay e (directBase sidCode C sid seeds ch st.1.1) st.2 ρ

end QromOT.BatchOT.Global.CertifiedFixed
