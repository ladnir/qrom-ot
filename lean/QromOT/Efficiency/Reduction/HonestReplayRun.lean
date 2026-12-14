import QromOT.Efficiency.Reduction.HonestReplay

namespace QromOT.BatchOT.Global.CertifiedFixed
open Cslib Cslib.Quantum Cslib.Crypto.Protocols.UC Cslib.Crypto.Protocols.UC.Quantum
open Cslib.Crypto.Protocols.UC.GlobalPort (Stamped)
open Cslib.Crypto.Protocols.UC.ProgrammableRO (Position)
open QromOT.BatchOTq AuthReceiverReplay AuthenticatedLayout Programmable SessionRouting

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1700000

variable {P : Params} {Sid J S W Ref : Type} [Session Sid] [DecidableEq Sid]
  [Wires W] [Fintype Ref] [DecidableEq Ref] {L R : J → Type}

noncomputable def effectivePreparingHandler (t : Sid) (prep : S → PMF S)
    (base : S → Word (A P Sid) → Word (B P)) (step : ∀ j, S → PMF (R j × S)) :
    (q : QOp W ⊕ (Σ j, Sum.elim L (Stamped (Position Sid 2) (SetupL P Sid 0)) j ↪ W)) →
    StateT (Cache P Sid × Runtime W Ref S) PMF (WidePorts P Sid W L R q)
  | .inr ⟨.inr (c,.eval),e⟩ => fun (d,s,ρ) =>
    (prep s).bind fun r => effectiveHandler t base step (.inr ⟨.inr (c,.eval),e⟩) (d,r,ρ)
  | .inr ⟨.inr (c,.program w),_⟩ => fun (d,s,ρ) =>
    match c with
    | .component ⟨i,none⟩ =>
      if i = t then PMF.pure (false,d,s,ρ)
      else match w with
      | [] => PMF.pure (true,d,s,ρ)
      | _ :: _ => (prep s).bind fun r => PMF.pure (true,deltaBatch (base r) i w ++ d,r,ρ)
    | _ => PMF.pure (false,d,s,ρ)
  | .inl op => effectiveHandler t base step (.inl op)
  | .inr ⟨.inl j,e⟩ => effectiveHandler t base step (.inr ⟨.inl j,e⟩)

private theorem host_preparing_replay
    (t : Sid) (prep : S → PMF S)
    (stable : ∀ s r, r ∈ (prep s).support → prep r = PMF.pure r)
    (base : S → Word (A P Sid) → Word (B P)) (step : ∀ j, S → PMF (R j × S))
    (q : QOp W ⊕ (Σ j, Sum.elim L (Stamped (Position Sid 2) (SetupL P Sid 0)) j ↪ W))
    (st : Cache P Sid × Runtime W Ref S) :
    (effectivePreparingHandler t prep base step q st).map (Prod.map id extend) =
      (ProbOracleComp.runWith (preparingHandler prep base step)
        ((((machine (L := L) (R := R) t).host W).handle q).run st.1)
        (extend st).2).map (fun ((r,d),u) => (r,d,u)) := by
  obtain ⟨d,s,ρ⟩ := st
  rcases q with op | ⟨j | ⟨c, _ | w⟩,e⟩
  · exact host_replay t base step (.inl op) (d,s,ρ)
  · exact host_replay t base step (.inr ⟨.inl j,e⟩) (d,s,ρ)
  · rw [QMachine.host_handle_inr]
    simp only [machine, StateT.run, ProbOracleComp.simulate_bind, ProbOracleComp.simulate_query,
      ProbOracleComp.simulate_pure, wireMap, ProbOracleComp.runWith_bind, ProbOracleComp.runWith_query,
      ProbOracleComp.runWith_pure, preparingHandler, oldHandler, QOp.map, closedHandler_unitary,
      effectivePreparingHandler, effectiveHandler, extend, PMF.map_bind, PMF.bind_bind,
      PMF.pure_map, PMF.pure_bind, Prod.map_apply, id_eq]
    have he : (Function.Embedding.inr : Scratch P Sid ↪ Scratch P Sid ⊕ Scratch P Sid).trans
        (resolve e) = e.trans (Function.Embedding.inl : W ↪ W ⊕ Scratch P Sid) := by
      ext i
      rfl
    rw [he]
    apply congrArg (PMF.bind _)
    funext r
    rw [evolve_replay, trans_inl_wiresEquiv, zeroExtend_evolve_place]
    rfl
  · rw [QMachine.host_handle_inr]
    rcases c with _ | _ | ⟨i,_ | j⟩
    · simp [machine, effectivePreparingHandler, StateT.run, extend]
    · simp [machine, effectivePreparingHandler, StateT.run, extend]
    · by_cases h : i = t
      · simp only [machine, effectivePreparingHandler, StateT.run, h, ↓reduceIte, extend,
          ProbOracleComp.simulate_pure, ProbOracleComp.runWith_pure, PMF.pure_map]
        rfl
      · simp only [machine, effectivePreparingHandler, StateT.run, h, ↓reduceIte, extend,
          ProbOracleComp.simulate_bind, ProbOracleComp.simulate_pure, simulate_readBatch_wire]
        have he : (Function.Embedding.inl : Scratch P Sid ↪ Scratch P Sid ⊕ Empty).trans
            (resolve e) = (Function.Embedding.inr : Scratch P Sid ↪ W ⊕ Scratch P Sid) := by
          ext j
          rfl
        rw [he, ProbOracleComp.runWith_bind, run_preparing_readBatch prep stable]
        cases w with
        | nil => simp [batchPreparation, deltaBatch, ProbOracleComp.runWith_pure, extend]
        | cons p ps =>
          simp only [PMF.bind_bind, PMF.map_bind, PMF.pure_bind, PMF.pure_map,
            ProbOracleComp.runWith_pure]
          rfl
    · simp [machine, effectivePreparingHandler, StateT.run, extend]

/-- The existing hosted replay caller preserves the law of every adaptive
schedule when the public oracle performs an idempotent classical preparation
before its first query. Nonempty accepted writes trigger the same preparation. -/
theorem run_preparing_replay {α : Type}
    (t : Sid) (prep : S → PMF S)
    (stable : ∀ s r, r ∈ (prep s).support → prep r = PMF.pure r)
    (base : S → Word (A P Sid) → Word (B P)) (step : ∀ j, S → PMF (R j × S))
    (Y : ProbOracleComp (WidePorts P Sid W L R) α) (s : S)
    (ρ : DeviceState (Wires.card W) Ref Unit) :
    (ProbOracleComp.runWith (preparingHandler prep base step)
      (((machine (L := L) (R := R) t).host W).link Y)
      (s, zeroExtend ρ (A P Sid + B P))).map Prod.fst =
    (ProbOracleComp.runWith (effectivePreparingHandler t prep base step) Y
      ([],s,ρ)).map Prod.fst := by
  unfold Machine.link
  rw [show ((machine (L := L) (R := R) t).host W).init = pure [] from rfl]
  rw [ProbOracleComp.sample_pure, pure_bind, ProbOracleComp.runWith_map, Machine.runWith_runFrom]
  let old := fun q (st : Cache P Sid × Runtime (W ⊕ Scratch P Sid) Ref S) =>
    (ProbOracleComp.runWith (preparingHandler prep base step)
      (((((machine (L := L) (R := R) t).host W).handle q).run st.1)) st.2).map
      (fun ((r,d),u) => (r,d,u))
  have h := ProbOracleComp.runWith_map_state_of_invariant
    (effectivePreparingHandler t prep base step) old extend (fun _ => True) (fun _ _ _ _ _ _ => trivial)
    (fun q st _ => host_preparing_replay t prep stable base step q st) Y ([],s,ρ) trivial
  change _ = ProbOracleComp.runWith old Y (extend ([],s,ρ)) at h
  change (((ProbOracleComp.runWith old Y (extend ([],s,ρ))).map
    (fun (a,b,c) => ((a,b),c))).map (Prod.map Prod.fst id)).map Prod.fst = _
  rw [← h]
  simp only [PMF.map_comp]
  rfl

end QromOT.BatchOT.Global.CertifiedFixed
