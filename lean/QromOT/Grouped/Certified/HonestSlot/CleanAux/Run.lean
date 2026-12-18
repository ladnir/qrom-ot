import QromOT.Grouped.Certified.HonestSlot.CleanAux.Bare
import QromOT.Grouped.Certified.Reduction.Gate.RunAux.Clean

/-! # X5g (generic): a clean book machine has the run of the book machine

`cleanBook E s D act x` is the book machine `bookOn` (S4) with the public evaluation replaced by
the issue of a compiled plan `D st` on `s` private scratch wires (the honest analogue of X4g2's
`cleanOn`). Its state is the state of `bookOn` (`X × CacheList S Sid`): the clock of the classical
action `act` and the programmed cache. Classical calls are `act`, programming is
`CacheList.program`.

**`clean_book_run`**: if every plan at a state whose cache has at most `limit` cells implements
the reply `directReply E base cache` within `s` scratch wires, then for every caller whose
programmed cells total at most `limit` (`IsCostBounded (portCost writePrice)`), the clean machine
has the run of the register-free book machine `bookBare E act x base` (`CertifiedGate.run_pad`,
with `store := id` and the cache length as potential).
-/

noncomputable section
namespace QromOT.BatchOT.Grouped.Lattice.Certified.Direct

open Cslib Cslib.Quantum Cslib.Crypto.Protocols.UC Cslib.Crypto.Protocols.UC.Quantum
open QromOT.BatchOTq QromOT.BatchOT.Global QromOT.BatchOT.Grouped.Shape
open QromOT.BatchOT.Grouped.Shape.Encoding
open QromOT.BatchOT.Global.CertifiedGate
set_option synthInstance.maxSize 2400
set_option maxHeartbeats 1200000
set_option backward.isDefEq.respectTransparency false

variable {P : Params} {S : Shape P} {Sid : Type} [DecidableEq Sid]
  (E : S.Encoding Sid) {X : Type}

/-- **The clean book machine**: the classical action `act` from clock `x`, programming into the
list cache, and on a public evaluation the issue of the plan `D st` on the `s` private scratch
wires. -/
def cleanBook (s : ℕ) (D : X × CacheList S Sid → Plan E.address.width E.width)
    (act : Action S X) (x : X) :
    QMachine (Fin s) (fun _ : Empty => Empty) OracleSpec.empty E.XL (XR S Sid) where
  State := X × CacheList S Sid
  init := pure (x, [])
  handle
    | .inl i => fun (y, cache) => pure ((act i y).1, (act i y).2, cache)
    | .inr (_, .eval) => fun st => do
      (D st).issue s
      pure ((), st)
    | .inr (c, .program ws) => fun (y, cache) =>
      let r := CacheList.program c ws cache
      pure (r.1, y, r.2)

omit [DecidableEq Sid] in
theorem cleanBook_eval (s : ℕ) (D : X × CacheList S Sid → Plan E.address.width E.width)
    (act : Action S X) (x : X) (c : GlobalPort.Caller (ProgrammableRO.Position Sid 2))
    (st : X × CacheList S Sid) :
    ((cleanBook E s D act x).handle (.inr (c, .eval))).run st =
      ((D st).issue s >>= fun _ => pure ((), st)) := rfl

variable {W Ref α : Type} [Wires W] [Fintype Ref] [DecidableEq Ref]

/-- **X5g, generic form: the clean book machine runs as the book machine** for every caller
within the write budget `limit`, when every plan at a cache of at most `limit` cells implements
the reply of the book machine within `s` scratch wires. -/
theorem clean_book_run (s limit : ℕ) (base : Base S Sid)
    (D : X × CacheList S Sid → Plan E.address.width E.width) (act : Action S X) (x : X)
    (ok : ∀ st : X × CacheList S Sid, st.2.length ≤ limit →
      (D st).impl (directReply E base st.2) s)
    {Y : E.CallerProgram W α} (hY : OracleComp.IsCostBounded (portCost writePrice) Y limit)
    (ρ : Encoding.Device W Ref) :
    (cleanBook E s D act x).run Y ρ = (bookBare E act x base).run Y ρ := by
  let M := bookBare E act x base
  let N := cleanBook E s D act x
  refine run_pad M N (fun x => x) (PMF.map_id _).symm _
    (fun x : X × CacheList S Sid => x.2.length) limit ?_ ?_ ?_ hY ρ
  · change ∀ z ∈ (ProbComp.eval (pure (x, ([] : CacheList S Sid)))).support, _
    rw [ProbComp.eval_pure, PMF.support_pure]
    rintro z rfl
    rfl
  · rintro (i | ⟨origin, req⟩) e ⟨y, cache⟩ t ht
    · exact pad_pure M N _ _ e _ _ _ t rfl rfl
    · cases req with
      | eval =>
        have hc := ok (y, cache) (Nat.le_trans (Nat.le_add_right _ _) ht)
        erw [QMachine.closedCall_inr N, cleanBook_eval, Plan.run hc e t, PMF.pure_map,
          ReceiverReal.call_gate M _ e (k := E.Width) (Function.Embedding.refl _)
            (xorGate (directReply E base cache)) (y, cache) () t rfl,
          SenderWideFlat.closed_empty, closedHandler_unitary, PMF.pure_map, PMF.pure_map]
        rfl
      | program w => exact pad_pure M N _ _ e _ _ _ t rfl rfl
  · rintro (i | ⟨origin, req⟩) e ⟨y, cache⟩ t ht r hr
    · erw [QMachine.closedCall_inr M] at hr
      simp only [M, bookBare, bookOn, StateT.run, ProbOracleComp.simulate_pure,
        ProbOracleComp.runWith_pure, PMF.pure_map, PMF.support_pure,
        Set.mem_singleton_iff] at hr
      subst r
      exact Nat.le_add_right _ _
    cases req with
    | eval =>
      erw [ReceiverReal.call_gate M _ e (k := E.Width) (Function.Embedding.refl _)
        (xorGate (directReply E base cache)) (y, cache) () t rfl,
        SenderWideFlat.closed_empty, closedHandler_unitary, PMF.pure_map,
        PMF.support_pure, Set.mem_singleton_iff] at hr
      subst r
      exact Nat.le_add_right _ _
    | program w =>
      erw [QMachine.closedCall_inr M] at hr
      simp only [M, bookBare, bookOn, StateT.run, ProbOracleComp.simulate_pure,
        ProbOracleComp.runWith_pure, PMF.pure_map, PMF.support_pure,
        Set.mem_singleton_iff] at hr
      subst r
      exact CacheList.length_program origin w cache

end QromOT.BatchOT.Grouped.Lattice.Certified.Direct
