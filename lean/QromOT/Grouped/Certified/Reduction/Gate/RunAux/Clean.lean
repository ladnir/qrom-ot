import QromOT.Grouped.Certified.Sender.DirectAux.Bare
import QromOT.Efficiency.Oracle.Gate.Dispatch

/-! # X4g2 (generic): a clean gate machine has the run of the direct machine

`cleanOn E sid C s base D m` is the direct machine `directOn` (X4d) with the public evaluation
replaced by the issue of a compiled plan `D st` on `s` private scratch wires (the binary template
`CertifiedFixed.senderWith`). Its state is the state of `directOn` (`S.Memory × CacheList S Sid`);
party, control, network and program are the handles of `directOn`.

**`clean_run`**: if every plan at a state whose cache has at most `limit` cells implements the
reply `directReply E base cache` within `s` scratch wires, then for every caller whose programmed
cells total at most `limit` (`IsCostBounded (portCost writePrice)`), the clean machine has the
run of the register-free direct machine `directBare` (`CertifiedGate.run_pad`, with `store := id`
and the cache length as potential; growth by `CacheList.length_program`).
-/

noncomputable section
namespace QromOT.BatchOT.Grouped.Lattice.Certified.Direct

open Cslib Cslib.Quantum Cslib.Crypto.Protocols.UC Cslib.Crypto.Protocols.UC.Quantum
open Cslib.Crypto.Protocols.UC.GlobalPort (Caller)
open Cslib.Crypto.Protocols.UC.ProgrammableRO (Position)
open QromOT.BatchOTq QromOT.BatchOT.Global QromOT.BatchOT.Grouped.Shape
open QromOT.BatchOT.Grouped.Shape.Encoding
open QromOT.BatchOT.Global.CertifiedGate
set_option synthInstance.maxSize 2400
set_option maxHeartbeats 1200000
set_option backward.isDefEq.respectTransparency false

variable {P : Params} {S : Shape P} {Sid : Type} [DecidableEq Sid]
  (E : S.Encoding Sid) (sid : Sid) (C : Finset (Fin 2))

/-- **The write price** of a call: the number of cells of a programming batch, zero otherwise. -/
def writePrice {J : Type} :
    J ⊕ (Caller (Position Sid 2) × Quantum.ProgrammableRO.Request S.Value) → ℕ
  | .inr (_, .program w) => w.length
  | _ => 0

/-- **The clean gate machine**: the classical handles of `directOn`, and on a public evaluation
the issue of the plan `D st` on the `s` private scratch wires. -/
def cleanOn (s : ℕ) (base : Base S Sid)
    (D : S.Memory × CacheList S Sid → Plan E.address.width E.width) (m : S.Memory) :
    QMachine (Fin s) (fun _ : Empty => Empty) OracleSpec.empty E.XL (XR S Sid) where
  State := S.Memory × CacheList S Sid
  init := pure (m, [])
  handle
    | .inl (.inl (i, x)) => fun (st, cache) =>
      let y := party C i x st
      pure (y.1, y.2, cache)
    | .inl (.inr (.inl _)) => fun s => pure (.inl none, s)
    | .inl (.inr (.inr q)) => fun (st, cache) =>
      let y := networkAt (directTable sid base cache) C q st
      pure (.inr y.1, y.2, cache)
    | .inr (_, .eval) => fun st => do
      (D st).issue s
      pure ((), st)
    | .inr (c, .program ws) => fun (st, cache) =>
      let r := CacheList.program c ws cache
      pure (r.1, st, r.2)

theorem cleanOn_eval (s : ℕ) (base : Base S Sid)
    (D : S.Memory × CacheList S Sid → Plan E.address.width E.width) (m : S.Memory)
    (c : Caller (Position Sid 2)) (st : S.Memory × CacheList S Sid) :
    ((cleanOn E sid C s base D m).handle (.inr (c, .eval))).run st =
      ((D st).issue s >>= fun _ => pure ((), st)) := rfl

variable {W Ref α : Type} [Wires W] [Fintype Ref] [DecidableEq Ref]

/-- **X4g2, generic form: the clean gate machine runs as the direct machine** for every caller
within the write budget `limit`, when every plan at a cache of at most `limit` cells implements
the reply of the direct machine within `s` scratch wires. -/
theorem clean_run (s limit : ℕ) (base : Base S Sid)
    (D : S.Memory × CacheList S Sid → Plan E.address.width E.width) (m : S.Memory)
    (ok : ∀ st : S.Memory × CacheList S Sid, st.2.length ≤ limit →
      (D st).impl (directReply E base st.2) s)
    {Y : E.CallerProgram W α} (hY : OracleComp.IsCostBounded (portCost writePrice) Y limit)
    (ρ : Encoding.Device W Ref) :
    (cleanOn E sid C s base D m).run Y ρ = (directBare E sid C base m).run Y ρ := by
  let M := directBare E sid C base m
  let N := cleanOn E sid C s base D m
  refine run_pad M N (fun x => x) (PMF.map_id _).symm _
    (fun x : S.Memory × CacheList S Sid => x.2.length) limit ?_ ?_ ?_ hY ρ
  · change ∀ x ∈ (ProbComp.eval (pure (m, ([] : CacheList S Sid)))).support, _
    rw [ProbComp.eval_pure, PMF.support_pure]
    rintro x rfl
    rfl
  · rintro ((⟨i, y⟩ | _ | q) | ⟨origin, req⟩) e ⟨st, cache⟩ t ht
    · exact pad_pure M N _ _ e _ _ _ t rfl rfl
    · exact pad_pure M N _ _ e _ _ _ t rfl rfl
    · exact pad_pure M N _ _ e _ _ _ t rfl rfl
    · cases req with
      | eval =>
        have hc := ok (st, cache) (Nat.le_trans (Nat.le_add_right _ _) ht)
        erw [QMachine.closedCall_inr N, cleanOn_eval, Plan.run hc e t, PMF.pure_map,
          ReceiverReal.call_gate M _ e (k := E.Width) (Function.Embedding.refl _)
            (xorGate (directReply E base cache)) (st, cache) () t rfl,
          SenderWideFlat.closed_empty, closedHandler_unitary, PMF.pure_map, PMF.pure_map]
        rfl
      | program w => exact pad_pure M N _ _ e _ _ _ t rfl rfl
  · rintro ((⟨i, y⟩ | _ | q) | ⟨origin, req⟩) e ⟨st, cache⟩ t ht r hr
    all_goals try
      erw [QMachine.closedCall_inr M] at hr
      simp only [M, directBare, directOn, StateT.run, ProbOracleComp.simulate_pure,
        ProbOracleComp.runWith_pure, PMF.pure_map, PMF.support_pure,
        Set.mem_singleton_iff] at hr
      subst r
      exact Nat.le_add_right _ _
    cases req with
    | eval =>
      erw [ReceiverReal.call_gate M _ e (k := E.Width) (Function.Embedding.refl _)
        (xorGate (directReply E base cache)) (st, cache) () t rfl,
        SenderWideFlat.closed_empty, closedHandler_unitary, PMF.pure_map,
        PMF.support_pure, Set.mem_singleton_iff] at hr
      subst r
      exact Nat.le_add_right _ _
    | program w =>
      erw [QMachine.closedCall_inr M] at hr
      simp only [M, directBare, directOn, StateT.run, ProbOracleComp.simulate_pure,
        ProbOracleComp.runWith_pure, PMF.pure_map, PMF.support_pure,
        Set.mem_singleton_iff] at hr
      subst r
      exact CacheList.length_program origin w cache

end QromOT.BatchOT.Grouped.Lattice.Certified.Direct
