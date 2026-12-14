import QromOT.Efficiency.Reduction.Inline
import QromOT.Efficiency.Reduction.DirectEval
import QromOT.Global.Sender.WideFlat
open Cslib

namespace QromOT.BatchOT.Global.CertifiedFixed
open Cslib Cslib.Quantum Cslib.Crypto.Protocols.UC Cslib.Crypto.Protocols.UC.Quantum
open QromOT.BatchOTq CorruptSender QromOT.BatchOT.FS QromOT.BatchOT.FS.KeyMemory
open QromOT.BatchOT.FS.Seeded QromOT.BatchOT.FS.Domains
open ReceiverIndependentProgramming

set_option backward.isDefEq.respectTransparency false
variable {P : Params} {W Ref : Type} [Wires W] [Fintype Ref] [DecidableEq Ref]
  [Nonempty P.Table] [Nonempty P.Seed] [Nonempty P.OutSeed]

def viewTables (v : KeyMemory.View P) : FixedTables.Tables P :=
  ⟨v.1.1, v.1.2, v.2.1.first, v.2.1.challenge⟩

noncomputable abbrev inlineRouted (keyS : ProbComp P.KeyCoins) (h : Seeded.Hashes P)
    (c : Dom4 → ℕ) (seed : (seededFour h c).State) (ch : Lattice.Challenge P) :=
  (fixedInline keyS h c seed ch).routeCorrupt {0}

theorem inline_device (keyS : ProbComp P.KeyCoins) (h : Seeded.Hashes P)
    (c : Dom4 → ℕ) (seed : (seededFour h c).State) (ch : Lattice.Challenge P)
    (v : KeyMemory.View P) (op : QOp (ReceiverWide.Register P W))
    (ρ : DeviceState (Wires.card (ReceiverWide.Register P W)) Ref Unit) :
    (inlineRouted keyS h c seed ch).closedCall (ReceiverWide.Register P W) Ref (.inl op) (v,ρ) =
      (closedHandler (ReceiverWide.Register P W) (.inl op) ρ).map (fun (r,r') => (r,(v,r'))) := by
  erw [QMachine.closedCall_inl, SenderWideFlat.closed_empty]
  rfl

private def hashId (h : HashPort) : Fin (h.inputBits P + h.outputBits P) ↪ FS.lend P (h.command P) := by
  cases h <;> exact Function.Embedding.refl _

theorem inline_hash (keyS : ProbComp P.KeyCoins) (h : Seeded.Hashes P)
    (c : Dom4 → ℕ) (seed : (seededFour h c).State) (ch : Lattice.Challenge P)
    (v : KeyMemory.View P) (ghost : FS.State P) {a b : ℕ}
    (R : NativeSequence.Routing P (PhysicalRouting.Wires P a b)) (e : Fin (a+b) ↪ W)
    (port : HashPort) (ρ : DeviceState (Wires.card (ReceiverWide.Register P W)) Ref Unit) :
    (inlineRouted keyS h c seed ch).closedCall (ReceiverWide.Register P W) Ref
      (ReceiverWide.routedHash R e port) (v,ρ) =
    (closedHandler (ReceiverWide.Register P W)
      (.inl ((NativeSequence.nativeOp R (ReceiverHybridSource.readTables ghost (viewTables v)) port).op.map
        (ReceiverWide.placement e))) ρ).map (fun (_,r) => (.inr none,(v,r))) := by
  let M := inlineRouted keyS h c seed ch
  let st := ReceiverHybridSource.readTables ghost (viewTables v)
  have hh : ((M.handle (.inr (.inr (port.command P)))).run v) = (do
      WriteExecution.evalOn ((hashId port).trans Function.Embedding.inr) (xorGate (port.answer P st))
      pure (.inr none,v)) := by cases port <;> rfl
  unfold ReceiverWide.routedHash
  erw [ReceiverReal.call_gate M (.inr (.inr (port.command P))) ((R.lend port).trans (ReceiverWide.placement e))
    (hashId port) (xorGate (port.answer P st)) v (.inr none) ρ hh]
  let op := (NativeSequence.nativeOp R st port).op.map (ReceiverWide.placement e)
  have ho : (⟨_, (hashId port).trans ((R.lend port).trans (ReceiverWide.placement e)),
      .unitary (xorGate (port.answer P st))⟩ : QOp (ReceiverWide.Register P W)) = op := by
    cases port <;> rfl
  exact ho ▸ congrArg (PMF.map (fun x : QDevice (ReceiverWide.Register P W) op ×
    DeviceState (Wires.card (ReceiverWide.Register P W)) Ref Unit =>
      (Sum.inr none,(v,x.2)))) (SenderWideFlat.closed_empty op ρ)

open AuthenticatedLayout SessionRouting CertifiedHash

variable {Sid : Type} [Session Sid] [DecidableEq Sid] {s : ℕ}

/-- Evaluate the inlined target and fixed foreign tables with one raw native
global answer. The original routing scratch is clean after the old schedule. -/
theorem inline_globalEval (sidCode : Sid ↪ BitString s) (C : Codecs P)
    (sid : Sid) (keyS : ProbComp P.KeyCoins) (B Q : ℕ) (t : SenderTape sidCode C B Q)
    (ch : Lattice.Challenge P) (d : Coins P) (m : Memory P) (ghost : FS.State P)
    (e : AuthReceiverReplay.Scratch P Sid ↪ W) (ρ : DeviceState (Wires.card W) Ref Unit) :
    let seeds := bankSeedTape sidCode C (senderDegrees B Q) t
    let ts := directTables sidCode C sid seeds ch d sid
    let v : KeyMemory.View P := ((ts.main,ts.bind), ⟨ts.first,ts.challenge⟩, m)
    let base := unpack (ForeignSeed.table (foreign sidCode C) (foreignSeedOf sidCode C seeds))
    let K := inlineRouted keyS (target C) (fun _ => 2 * B) (senderTapeEquiv sidCode C B Q t).1 ch
    ProbOracleComp.runWith (K.closedCall (ReceiverWide.Register P W) Ref)
      (ReceiverWide.wideQuery (GlobalLayout.layout P Sid) sid
        (Programmable.answer (GlobalLayout.layout P Sid) {tables := base}) e)
      (v, ReceiverWide.prepare (P := P) ρ) =
    PMF.pure ((), (v, ReceiverWide.prepare (P := P)
      (ρ.evolve (place (ReceiverWide.pubPos e) (xorGate (directBase sidCode C sid seeds ch d)))))) := by
  intro seeds ts v base K
  exact directBase_wide_eval sidCode C sid seeds ch d ghost _ v e ρ
    (inline_device keyS (target C) _ _ ch v)
    (fun port r => inline_hash keyS (target C) _ _ ch v ghost _ e port r)

end QromOT.BatchOT.Global.CertifiedFixed
