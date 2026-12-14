import QromOT.Global.Authenticated.Receiver.Replay
import CslibFrontier.Languages.Probabilistic.Oracle.Simulation.Combinators

/-! # Coupling a native endpoint with authenticated foreign-write replay -/

noncomputable section
set_option backward.isDefEq.respectTransparency false
namespace QromOT.BatchOT.Global.AuthReceiverReplayMatch

open Cslib Cslib.Quantum Cslib.Crypto.Protocols.UC Cslib.Crypto.Protocols.UC.Quantum
open Cslib.Crypto.Protocols.UC.GlobalPort (Caller Stamped outside)
open Cslib.Crypto.Protocols.UC.ProgrammableRO (Position Writes)
open Cslib.Crypto.Protocols.UC.Quantum.ProgrammableRO (held)
open QromOT.BatchOTq AuthenticatedLayout AuthReceiverReplay

variable {P : Params} {Sid J σ τ : Type} [Session Sid] [DecidableEq Sid] {L R : J → Type}
variable {W Ref : Type} [Wires W] [Fintype Ref] [DecidableEq Ref]

abbrev Query (P : Params) (Sid W : Type) [Session Sid] {J : Type} (L : J → Type) :=
  QOp W ⊕ (Σ j, Sum.elim L (Stamped (Position Sid 2) (SetupL P Sid 0)) j ↪ W)

def permitted (t : Sid) (C : Finset (Fin 2)) : Query P Sid W L → Prop
  | .inr ⟨.inr (c,_),_⟩ => c ∈ outside (held t 2) Position.party C
  | _ => True

/-- The actual stamped bank, including its target and foreign cache, is
threaded alongside the endpoint memory. -/
def nativeHandler (step : ∀ j, τ × Bank P Sid → PMF (R j × τ × Bank P Sid)) :
    (q : Query P Sid W L) → StateT (Runtime W Ref (τ × Bank P Sid)) PMF (WidePorts P Sid W L R q)
  | .inl op => fun ((u,g),ρ) => (closedHandler (Ref := Ref) W (.inl op) ρ).map
      (fun (a,ρ') => (a,(u,g),ρ'))
  | .inr ⟨.inl j,_⟩ => fun ((u,g),ρ) => (step j (u,g)).map (fun (r,u',g') => (r,(u',g'),ρ))
  | .inr ⟨.inr (_, .eval),e⟩ => fun ((u,g),ρ) =>
    PMF.pure ((),(u,g),ρ.evolve (place (e.trans Wires.equiv.toEmbedding) (xorGate (bankAnswer g))))
  | .inr ⟨.inr (c, .program w),_⟩ => fun ((u,g),ρ) =>
    let r := g.program c w
    PMF.pure (r.1,(u,r.2),ρ)

/-- A coupling is needed only for the classical endpoint activations. The
setup calls and device operations have fixed interpretations. -/
structure ClassicalCoupling (t : Sid) (publicBank : σ → Bank P Sid)
    (oldStep : ∀ j, σ → PMF (R j × σ))
    (nativeStep : ∀ j, τ × Bank P Sid → PMF (R j × τ × Bank P Sid))
    (I : σ → τ → Prop) where
  joint : ∀ j, σ → τ → Bank P Sid → PMF (R j × σ × τ × Bank P Sid)
  old : ∀ j s u g d, I s u → agrees t d (publicBank s) g →
    (joint j s u g).map (fun (r,s',_,_) => (r,s')) = oldStep j s
  native : ∀ j s u g d, I s u → agrees t d (publicBank s) g →
    (joint j s u g).map (fun (r,_,u',g') => (r,u',g')) = nativeStep j (u,g)
  preserve : ∀ j s u g d, I s u → agrees t d (publicBank s) g →
    ∀ r s' u' g', (r,s',u',g') ∈ (joint j s u g).support →
      I s' u' ∧ (∀ i x, i ≠ t → (publicBank s').lookup (i,x) = (publicBank s).lookup (i,x)) ∧
      (∀ i x, i ≠ t → g'.lookup (i,x) = g.lookup (i,x)) ∧
      (∀ x, (publicBank s').lookup (t,x) = g'.lookup (t,x))

abbrev JointState (P : Params) (Sid W Ref σ τ : Type) [Session Sid] [Wires W]
    [Fintype Ref] [DecidableEq Ref] :=
  Cache P Sid × σ × τ × Bank P Sid × DeviceState (Wires.card W) Ref Unit

def oldState : JointState P Sid W Ref σ τ → Cache P Sid × Runtime W Ref σ
  | (d,s,_,_,ρ) => (d,s,ρ)

def nativeState : JointState P Sid W Ref σ τ → Runtime W Ref (τ × Bank P Sid)
  | (_,_,u,g,ρ) => ((u,g),ρ)

def invariant (t : Sid) (pub : σ → Bank P Sid) (I : σ → τ → Prop) :
    JointState P Sid W Ref σ τ → Prop
  | (d,s,u,g,_) => I s u ∧ agrees t d (pub s) g

def cacheAfter (t : Sid) (base : Bank P Sid) (d : Cache P Sid)
    (c : Caller (Position Sid 2)) (w : Writes (Value (P := P))) : Bool × Cache P Sid :=
  match c with
  | .component ⟨sid,none⟩ =>
    if sid = t then (false,d) else (true,deltaBatch (bankAnswer base) sid w ++ d)
  | _ => (false,d)

def jointHandler (t : Sid) (pub : σ → Bank P Sid)
    (step : ∀ j, σ → τ → Bank P Sid → PMF (R j × σ × τ × Bank P Sid)) :
    (q : Query P Sid W L) → StateT (JointState P Sid W Ref σ τ) PMF (WidePorts P Sid W L R q)
  | .inl op => fun (d,s,u,g,ρ) => (closedHandler (Ref := Ref) W (.inl op) ρ).map
    (fun (a,ρ') => (a,d,s,u,g,ρ'))
  | .inr ⟨.inl j,_⟩ => fun (d,s,u,g,ρ) => (step j s u g).map (fun (r,s',u',g') => (r,d,s',u',g',ρ))
  | .inr ⟨.inr (_, .eval),e⟩ => fun (d,s,u,g,ρ) =>
    PMF.pure ((),d,s,u,g,ρ.evolve (place (e.trans Wires.equiv.toEmbedding) (xorGate (bankAnswer g))))
  | .inr ⟨.inr (c, .program w),_⟩ => fun (d,s,u,g,ρ) =>
    let r := g.program c w
    PMF.pure (r.1,(cacheAfter t (pub s) d c w).2,s,u,r.2,ρ)

variable {t : Sid} {C : Finset (Fin 2)} {pub : σ → Bank P Sid}
  {old : ∀ j, σ → PMF (R j × σ)} {native : ∀ j, τ × Bank P Sid → PMF (R j × τ × Bank P Sid)}
  {I : σ → τ → Prop} (K : ClassicalCoupling t pub old native I)

theorem joint_preserve (q : Query P Sid W L) (z : JointState P Sid W Ref σ τ)
    (hq : permitted t C q) (hz : invariant t pub I z) (r z')
    (hm : (r,z') ∈ (jointHandler t pub K.joint q z).support) : invariant t pub I z' := by
  rcases z with ⟨d,s,u,g,ρ⟩
  rcases q with op | ⟨j | ⟨c, _ | w⟩,e⟩
  · obtain ⟨⟨a,ρ'⟩,_,he⟩ := (PMF.mem_support_map_iff ..).mp hm
    cases he
    exact hz
  · obtain ⟨⟨a,s',u',g'⟩,hh,he⟩ := (PMF.mem_support_map_iff ..).mp hm
    have hp := K.preserve j s u g d hz.1 hz.2 a s' u' g' hh
    cases he
    exact ⟨hp.1, agrees_target_step t d _ _ _ _ hz.2 hp.2.1 hp.2.2.1 hp.2.2.2⟩
  · have he := (PMF.mem_support_pure_iff ..).mp hm
    cases he
    exact hz
  · have he := (PMF.mem_support_pure_iff ..).mp hm
    cases he
    exact ⟨hz.1, (agrees_outside_program t C d (pub s) g hz.2 c hq w).2⟩

theorem joint_old (q : Query P Sid W L) (z : JointState P Sid W Ref σ τ)
    (hq : permitted t C q) (hz : invariant t pub I z) :
    (jointHandler t pub K.joint q z).map (Prod.map id oldState) =
      effectiveHandler t (bankAnswer ∘ pub) old q (oldState z) := by
  rcases z with ⟨d,s,u,g,ρ⟩
  rcases q with op | ⟨j | ⟨c, _ | w⟩,e⟩
  · simp [jointHandler, effectiveHandler, PMF.map_comp, Function.comp_def, oldState]
  · rw [show effectiveHandler t (bankAnswer ∘ pub) old (.inr ⟨.inl j,e⟩)
      (oldState (d,s,u,g,ρ)) = (old j s).map (fun (r,s') => (r,d,s',ρ)) from rfl,
      ← K.old j s u g d hz.1 hz.2]
    simp [jointHandler, PMF.map_comp, Function.comp_def, oldState]
  · simp only [jointHandler, effectiveHandler, PMF.pure_map, Prod.map_apply, id_eq,
      oldState, Function.comp_apply]
    rw [hz.2.2]
  · have h := (agrees_outside_program t C d (pub s) g hz.2 c hq w).1
    change (cacheAfter t (pub s) d c w).1 = _ at h
    simp only [jointHandler, PMF.pure_map, Prod.map_apply, id_eq, oldState, ← h]
    rcases c with _ | _ | ⟨sid, _ | i⟩
    · rfl
    · rfl
    · by_cases hs : sid = t <;> simp [effectiveHandler, cacheAfter, hs]
    · rfl

theorem joint_native (t : Sid) (pub : σ → Bank P Sid)
    (joint : ∀ j, σ → τ → Bank P Sid → PMF (R j × σ × τ × Bank P Sid))
    (q : Query P Sid W L) (z : JointState P Sid W Ref σ τ)
    (h : ∀ j, (joint j z.2.1 z.2.2.1 z.2.2.2.1).map (fun (r,_,u',g') => (r,u',g')) =
      native j (z.2.2.1, z.2.2.2.1)) :
    (jointHandler t pub joint q z).map (Prod.map id nativeState) =
      nativeHandler native q (nativeState z) := by
  rcases z with ⟨d,s,u,g,ρ⟩
  rcases q with op | ⟨j | ⟨c, _ | w⟩,e⟩
  · simp [jointHandler, nativeHandler, PMF.map_comp, Function.comp_def, nativeState]
  · rw [show nativeHandler native (.inr ⟨.inl j,e⟩)
      (nativeState (d,s,u,g,ρ)) = (native j (u,g)).map (fun (r,u',g') => (r,(u',g'),ρ)) from rfl,
      ← h j]
    simp [jointHandler, PMF.map_comp, Function.comp_def, nativeState]
  · simp [jointHandler, nativeHandler, nativeState]
  · simp [jointHandler, nativeHandler, nativeState]
include K in
set_option maxHeartbeats 1000000 in
/-- The compiled old caller and the same stamped caller at the native bank
have the same result distribution. The caller may adapt to all previous
replies, and its advice may be entangled with a reference. -/
theorem run_native {α : Type}
    (Y : ProbOracleComp (WidePorts P Sid W L R) α) (hY : Y.QueriesSatisfy (permitted t C))
    (s : σ) (u : τ) (g : Bank P Sid) (ρ : DeviceState (Wires.card W) Ref Unit)
    (hI : I s u) (hbank : agrees t ([] : Cache P Sid) (pub s) g) :
    (ProbOracleComp.runWith (oldHandler (bankAnswer ∘ pub) old)
      (((machine (L := L) (R := R) t).host W).link Y)
      (s, zeroExtend ρ (A P Sid + B P))).map Prod.fst =
    (ProbOracleComp.runWith (nativeHandler native) Y ((u,g),ρ)).map Prod.fst := by
  rw [run_replay]
  let z : JointState P Sid W Ref σ τ := ([],s,u,g,ρ)
  have hz : invariant t pub I z := ⟨hI,hbank⟩
  have h₁ := ProbOracleComp.runWith_map_fst_simulation_of_queries
    (jointHandler t pub K.joint) (effectiveHandler t (bankAnswer ∘ pub) old)
    (PMF.pure ∘ oldState) (permitted t C) (invariant t pub I)
    (joint_preserve K) (fun q st hq hs => by
      simp only [PMF.pure_bind, PMF.pure_map, Function.comp_def]
      exact joint_old K q st hq hs) Y z hY hz
  have h₂ := ProbOracleComp.runWith_map_fst_simulation_of_queries
    (jointHandler t pub K.joint) (nativeHandler native)
    (PMF.pure ∘ nativeState) (permitted t C) (invariant t pub I)
    (joint_preserve K) (fun q st _ hs => by
      have h := joint_native t pub K.joint q st
        (fun j => K.native j _ _ _ st.1 hs.1 hs.2)
      simp only [PMF.pure_bind, PMF.pure_map, Function.comp_def]
      exact h) Y z hY hz
  simp only [Function.comp_apply, PMF.pure_bind] at h₁ h₂
  exact h₁.symm.trans h₂
end QromOT.BatchOT.Global.AuthReceiverReplayMatch
