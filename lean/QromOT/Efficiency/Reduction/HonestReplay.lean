import QromOT.Efficiency.Reduction.HonestHoist

namespace QromOT.BatchOT.Global.CertifiedFixed
open Cslib Cslib.Quantum Cslib.Crypto.Protocols.UC Cslib.Crypto.Protocols.UC.Quantum
open Cslib.Crypto.Protocols.UC.ProgrammableRO (Writes)
open QromOT.BatchOTq AuthReceiverReplay AuthenticatedLayout Programmable SessionRouting

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1500000

variable {P : Params} {Sid J S W Ref : Type} [Session Sid] [DecidableEq Sid]
  [Wires W] [Fintype Ref] [DecidableEq Ref] {L R : J → Type}

/-- Ordinary public queries enter the passive prefix before applying the
coherent answer gate. All other instructions retain the public endpoint law. -/
noncomputable def preparingHandler (prep : S → PMF S) (base : S → Word (A P Sid) → Word (B P))
    (step : ∀ j, S → PMF (R j × S)) :
    (q : QOp W ⊕ (Σ j, Sum.elim L (PublicLend (A P Sid) (B P)) j ↪ W)) →
    StateT (Runtime W Ref S) PMF (Ports P Sid W L R q)
  | .inr ⟨.inr .eval,e⟩ => fun (s,d) =>
    (prep s).bind fun s' => oldHandler base step (.inr ⟨.inr .eval,e⟩) (s',d)
  | .inl op => oldHandler base step (.inl op)
  | .inr ⟨.inl j,e⟩ => oldHandler base step (.inr ⟨.inl j,e⟩)

omit [DecidableEq Sid] in
theorem run_preparing_readPublic (prep : S → PMF S)
    (base : S → Word (A P Sid) → Word (B P)) (step : ∀ j, S → PMF (R j × S))
    (s : S) (d : DeviceState (Wires.card W) Ref Unit) (a : Word (A P Sid)) :
    ProbOracleComp.runWith (preparingHandler (W := W ⊕ Scratch P Sid) prep base step)
      (ReceiverBasisRead.readPublic (OtherL := L) (OtherSpec := R) Function.Embedding.inr a)
      (s,zeroExtend d (A P Sid + B P)) =
    (prep s).bind fun r => PMF.pure (base r a,r,zeroExtend d (A P Sid + B P)) := by
  rw [← congrArg (PMF.bind (prep s)) (funext fun r => run_old_readPublic (W := W) (L := L) base step r d a)]
  unfold ReceiverBasisRead.readPublic ReceiverBasisRead.readWord
  simp only [ProbOracleComp.runWith_bind, ProbOracleComp.runWith_query, preparingHandler,
    oldHandler, closedHandler_unitary, PMF.pure_map, PMF.pure_bind, PMF.bind_bind]
  rfl

/-- The replay wrapper enters the ordinary public setup only for nonempty writes. -/
noncomputable def batchPreparation {α : Type} (prep : S → PMF S) (s : S) : List α → PMF S
  | [] => PMF.pure s
  | _ :: _ => prep s

omit [DecidableEq Sid] in/-- A submitted batch prepares exactly once when it is nonempty. The replay
keeps first-match order and returns its quantum scratch to the zero state. -/
theorem run_preparing_readBatch (prep : S → PMF S)
    (stable : ∀ s r, r ∈ (prep s).support → prep r = PMF.pure r)
    (base : S → Word (A P Sid) → Word (B P)) (step : ∀ j, S → PMF (R j × S))
    (s : S) (d : DeviceState (Wires.card W) Ref Unit) (i : Sid)
    (ws : Writes (Value (P := P))) :
    ProbOracleComp.runWith (preparingHandler (W := W ⊕ Scratch P Sid) prep base step)
      (readBatch (L := L) (R := R) Function.Embedding.inr i ws)
      (s,zeroExtend d (A P Sid + B P)) =
    (batchPreparation prep s ws).bind fun r =>
      PMF.pure (deltaBatch (base r) i ws,r,zeroExtend d (A P Sid + B P)) := by
  induction ws generalizing s with
  | nil => rw [readBatch, ProbOracleComp.runWith_pure, batchPreparation, PMF.pure_bind]; rfl
  | cons b bs ih =>
    obtain ⟨a,v⟩ := b
    rw [readBatch, ProbOracleComp.runWith_bind, run_preparing_readPublic,
      PMF.bind_bind]
    apply Cslib.Probability.PMF.bind_congr_on_support _ _ _
    intro r hr
    rw [PMF.pure_bind, ProbOracleComp.runWith_bind, ih]
    have hstay : batchPreparation prep r bs = PMF.pure r := by
      cases bs
      · rfl
      · exact stable s r hr
    rw [hstay, PMF.pure_bind, PMF.pure_bind, ProbOracleComp.runWith_pure]
    rfl

end QromOT.BatchOT.Global.CertifiedFixed
