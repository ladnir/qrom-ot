import QromOT.Efficiency.Execution.ReplayScan

/-! # The replay evaluator's actual scratch and gate requests -/

noncomputable section

namespace QromOT.BatchOT.Global.CertifiedReplay

open Cslib Cslib.Quantum Cslib.Crypto.Protocols.UC Cslib.Crypto.Protocols.UC.Quantum
open Cslib.Crypto.Protocols.UC.GlobalPort (Caller)
open Cslib.Crypto.Protocols.UC.ProgrammableRO (Position Writes)
open QromOT.BatchOTq AuthenticatedLayout AuthReceiverReplay Programmable
open OracleComp (IsQueryBounded IsCostBounded)

variable {P : Params} {Sid J W : Type} [Session Sid] [DecidableEq Sid] {L R : J → Type}

omit [DecidableEq Sid] in
/-- One literal basis read uses load, public evaluation, measure, and clear.
This count includes the three device operations, unlike the public budget. -/
theorem basisRead_requests (e : Scratch P Sid ↪ W) (a : SessionRouting.Word (A P Sid)) :
    IsQueryBounded (ReceiverBasisRead.readPublic (OtherL := L) (OtherSpec := R) e a) 4 := by
  unfold ReceiverBasisRead.readPublic ReceiverBasisRead.readWord
  have req (q : _) : IsQueryBounded (ProbOracleComp.query (spec := Ports P Sid W L R) q) 1 :=
    IsCostBounded.query _
  exact (req (.inl _)).bind (n := 1) (m := 3) fun _ =>
    (req (.inr ⟨.inr .eval,e⟩)).bind (n := 1) (m := 2) fun _ =>
      (req (.inl _)).bind (n := 1) (m := 1) fun _ =>
        (req (.inl _)).bind (n := 1) (m := 0) fun _ => .pure _ 0

omit [DecidableEq Sid] in
theorem readBatch_requests (e : Scratch P Sid ↪ W) (s : Sid) (w : Writes (Value (P := P))) :
    IsQueryBounded (readBatch (L := L) (R := R) e s w) (4 * w.length) := by
  induction w with
  | nil => exact .pure _ _
  | cons kv w ih =>
    obtain ⟨x,v⟩ := kv
    rw [List.length_cons, Nat.mul_succ, Nat.add_comm]
    unfold readBatch
    exact (basisRead_requests e (encodeAddress s x)).bind (fun _ =>
      ih.bind (m := 0) (fun _ => .pure _ 0))

/-- Device requests made by the actual compiler. Authorization and framing
work are accounted separately, even on commands making no device requests. -/
def replayCalls (P : Params) (Sid : Type) : Command P Sid J → ℕ
  | .inl _ => 1
  | .inr (_, .eval) => 2
  | .inr (_, .program writes) => 4 * writes.length

theorem handle_requests (t : Sid) (q : Command P Sid J) (d : Cache P Sid) :
    IsQueryBounded (((machine (L := L) (R := R) t).handle q).run d) (replayCalls P Sid q) := by
  rcases q with j | ⟨c, _ | w⟩
  · apply (OracleComp.isCostBounded_map_iff _ _ _).mpr
    exact IsCostBounded.query _
  · have req (q : _) : IsQueryBounded
        (ProbOracleComp.query (spec := Ports P Sid (Scratch P Sid ⊕ Scratch P Sid) L R) q) 1 :=
      IsCostBounded.query _
    exact (req (.inr ⟨.inr .eval, Function.Embedding.inr⟩)).bind (m := 1) fun _ =>
      (req (.inl _)).bind (m := 0) fun _ => .pure _ 0
  · rcases c with _ | _ | ⟨s, _ | i⟩
    · exact .pure _ _
    · exact .pure _ _
    · by_cases h : s = t
      · simp only [machine, StateT.run, h, ite_true]
        exact .pure _ _
      · simp only [machine, StateT.run, h, ite_false]
        exact (readBatch_requests _ s w).bind (m := 0) fun _ => .pure _ 0
    · exact .pure _ _

/-- A replay evaluation is an ordinary public call followed by the reversible
correction circuit on the same wires, with no measurement and no cache update. -/
theorem coherent_eval (t : Sid) (c : Caller (Position Sid 2)) (n : ℕ) :
    ∃ (f : Bits (n * (A P Sid + B P)) → Bits (A P Sid) → Bits (B P))
      (encode : ∀ d : Cache P Sid, d.length = n → Bits (n * (A P Sid + B P))),
      UCost (A P Sid + B P) (fun σ => xorGate (f σ)) (lookupWork P Sid n) ∧
      ∀ d hn, (((machine (L := L) (R := R) t).handle (.inr (c, .eval))).run d) = (do
        ProbOracleComp.query (spec := Ports P Sid (Scratch P Sid ⊕ Scratch P Sid) L R)
          (.inr ⟨.inr .eval, Function.Embedding.inr⟩)
        ProbOracleComp.query (spec := Ports P Sid (Scratch P Sid ⊕ Scratch P Sid) L R)
          (.inl ⟨_, Function.Embedding.inr, .unitary (xorGate (f (encode d hn)))⟩)
        pure ((), d)) := by
  obtain ⟨f,hcost,enc,hgate⟩ := correction_xor_cost (P := P) (Sid := Sid) n
  refine ⟨f,enc,hcost,fun d hn => ?_⟩
  rw [hgate d hn]
  rfl

end QromOT.BatchOT.Global.CertifiedReplay
