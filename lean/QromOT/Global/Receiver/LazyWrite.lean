import QromOT.Global.Receiver.HybridSource
import QromOT.Global.Receiver.Shadow
import CslibFrontier.Crypto.Protocols.UC.Quantum.ClosedRun
import CslibFrontier.Languages.Probabilistic.Oracle.Simulation

/-! # Lazy sampling at the first receiver write -/

noncomputable section
namespace QromOT.BatchOT.Global.ReceiverLazyWrite

open Cslib

section Cut

variable {ι τ σ α : Type} {spec : ι → Type}

abbrev Pending {ι : Type} (spec : ι → Type) (α : Type) :=
  Σ q : ι, spec q → OracleComp spec α

/-- Stop immediately before the first matching call. Preserve the entire
dependent continuation, including how it uses the reply to that call. -/
def beforeCall (stop : ι → Bool) : OracleComp spec α → OracleComp spec (α ⊕ Pending spec α)
  | .pure a => pure (.inl a)
  | .liftBind q cont =>
    if stop q then pure (.inr ⟨q, cont⟩)
    else PFunctor.FreeM.liftBind q fun r => beforeCall stop (cont r)

def resume : α ⊕ Pending spec α → OracleComp spec α
  | .inl a => pure a
  | .inr ⟨q, cont⟩ => PFunctor.FreeM.liftBind q cont

theorem beforeCall_resume (stop : ι → Bool) (Z : OracleComp spec α) :
    beforeCall stop Z >>= resume = Z := by
  induction Z with
  | pure a => rfl
  | liftBind q cont ih =>
    by_cases h : stop q = true
    · simp only [beforeCall, h, ite_true, pure_bind]
      rfl
    · simp only [beforeCall, h]
      change PFunctor.FreeM.liftBind q (fun r => beforeCall stop (cont r) >>= resume) = _
      exact congrArg (PFunctor.FreeM.liftBind q) (funext ih)

variable (common : (q : ι) → τ → PMF (spec q × τ))
variable (actual : (q : ι) → σ → PMF (spec q × σ))

/-- Until the cut, replacing the private state component preserves the
full result and state, provided every non-triggering step commutes with
that replacement. The state can include an arbitrary quantum register. -/
theorem run_beforeCall (stop : ι → Bool) (put : τ → σ)
    (step : ∀ q, stop q = false → ∀ s,
      actual q (put s) = (common q s).map (Prod.map id put))
    (Z : OracleComp spec α) (s : τ) :
    OracleComp.runWith actual (beforeCall stop Z) (put s) =
      (OracleComp.runWith common (beforeCall stop Z) s).map (Prod.map id put) := by
  induction Z generalizing s with
  | pure a => simp only [beforeCall, OracleComp.runWith_pure, PMF.pure_map]; rfl
  | liftBind q cont ih =>
    cases h : stop q
    · simp only [beforeCall, h, Bool.false_eq_true, ite_false]
      change (actual q (put s)).bind (fun x => OracleComp.runWith actual
        (beforeCall stop (cont x.1)) x.2) =
        ((common q s).bind (fun x => OracleComp.runWith common
          (beforeCall stop (cont x.1)) x.2)).map (Prod.map id put)
      rw [step q h s, PMF.bind_map, PMF.map_bind]
      exact congrArg (PMF.bind (common q s)) (funext fun x => ih x.1 x.2)
    · simp only [beforeCall, h, ite_true, OracleComp.runWith_pure, PMF.pure_map]
      rfl

def afterPrefix {U : Type} (draw : PMF U) (stop : ι → Bool) (put : U → τ → σ)
    (Z : OracleComp spec α) (s : τ) : PMF α :=
  (OracleComp.runWith common (beforeCall stop Z) s).bind fun x =>
    match x.1 with
    | .inl a => PMF.pure a
    | .inr call => draw.bind fun u =>
      (OracleComp.runWith actual (resume (.inr call)) (put u x.2)).map Prod.fst

/-- An independent parameter can be drawn after a stopped adaptive prefix.
The parameter may affect all later calls and the trigger reply itself.
Any observation that stops without a trigger returns without consulting it.
This law preserves the branch-specific continuation and full machine state
at the point of the draw. -/
theorem run_lazy_parameter {U : Type} (draw : PMF U) (stop : ι → Bool) (put : U → τ → σ)
    (step : ∀ u q, stop q = false → ∀ s,
      actual q (put u s) = (common q s).map (Prod.map id (put u)))
    (Z : OracleComp spec α) (s : τ) :
    (draw.bind fun u => (OracleComp.runWith actual Z (put u s)).map Prod.fst) =
      afterPrefix common actual draw stop put Z s := by
  unfold afterPrefix
  calc
    _ = draw.bind (fun u => (OracleComp.runWith common (beforeCall stop Z) s).bind fun x =>
        (OracleComp.runWith actual (resume x.1) (put u x.2)).map Prod.fst) := by
      apply congrArg (PMF.bind draw)
      funext u
      conv_lhs => rw [← beforeCall_resume stop Z, OracleComp.runWith_bind,
        run_beforeCall common actual stop (put u) (step u), PMF.bind_map, PMF.map_bind]
      rfl
    _ = _ := by
      rw [PMF.bind_comm]
      apply congrArg (PMF.bind (OracleComp.runWith common (beforeCall stop Z) s))
      funext x
      rcases x with ⟨a | call, t⟩
      · simp only [resume, OracleComp.runWith_pure, PMF.pure_map, PMF.bind_const]
      · rfl

/-- Every saved call really is a trigger, and a state invariant preserved by
the earlier calls still holds at that point. -/
theorem support_beforeCall (stop : ι → Bool) (inv : τ → Prop)
    (step : ∀ q, stop q = false → ∀ s, inv s → ∀ x ∈ (common q s).support, inv x.2)
    (Z : OracleComp spec α) (s : τ) (hs : inv s)
    (x : (α ⊕ Pending spec α) × τ)
    (hx : x ∈ (OracleComp.runWith common (beforeCall stop Z) s).support) :
    inv x.2 ∧ match x.1 with
      | .inl _ => True
      | .inr call => stop call.1 = true := by
  induction Z generalizing s with
  | pure a =>
    simp only [beforeCall, OracleComp.runWith_pure, PMF.mem_support_pure_iff] at hx
    subst x
    exact ⟨hs, trivial⟩
  | liftBind q cont ih =>
    cases h : stop q
    · simp only [beforeCall, h, Bool.false_eq_true, ite_false] at hx
      change x ∈ ((common q s).bind fun y =>
        OracleComp.runWith common (beforeCall stop (cont y.1)) y.2).support at hx
      rw [PMF.mem_support_bind_iff] at hx
      obtain ⟨y, hy, hxy⟩ := hx
      exact ih y.1 y.2 (step q h s hs y hy) hxy
    · simp only [beforeCall, h, ite_true, OracleComp.runWith_pure, PMF.mem_support_pure_iff] at hx
      subst x
      exact ⟨hs, h⟩

end Cut
section Native

open Cslib.Quantum Cslib.Crypto.Protocols.UC Cslib.Crypto.Protocols.UC.Quantum
open QromOT.BatchOTq ReceiverShadow FourPort Programmable

variable {P : Params} {Sid K V W Ref : Type} {a b : ℕ} [DecidableEq Sid]
variable [Wires W] [Fintype Ref] [DecidableEq Ref]

abbrev Caller (P : Params) (K V W : Type) (a b : ℕ) :=
  QPorts W (Lends P K a b) (Replies P K V)

abbrev Raw (P : Params) (K V W : Type) (a b : ℕ) :=
  probOracleSpec (Caller P K V W a b)

abbrev Run (P : Params) (Sid K V W Ref : Type) [Wires W]
    [Fintype Ref] [DecidableEq Ref] (a b : ℕ) :=
  RunState P Sid K V a b × DeviceState (Wires.card (W ⊕ ReceiverShadow.Reg)) Ref Unit

def firstKey {P : Params} {K W : Type} {a b : ℕ} :
    (ℕ ⊕ (QOp W ⊕ (Σ i, Lends P K a b i ↪ W))) → Bool
  | .inr (.inr ⟨.inl (.inr _), _⟩) => true
  | _ => false

def hide (bank : State P Sid → State P Sid) (fire : Fire P Sid K V)
    (s : RunState P Sid K V a b) : RunState P Sid K V a b :=
  {s with g := if s.before.isSome then bank s.g else s.g, fire}

def rawOracle (L : Layout P Sid a b) (sid : Sid)
    (init : ProbComp (RunState P Sid K V a b)) :
    (q : _) → Run P Sid K V W Ref a b → PMF (Raw P K V W a b q × Run P Sid K V W Ref a b) :=
  OracleComp.sumHandler (m := fun β => Run P Sid K V W Ref a b → PMF (β × Run P Sid K V W Ref a b))
    (fun n s => (ProbComp.unifOracle n).map (·, s)) (QMachine.closedCall (machine L sid init) W Ref)

private theorem closedCall_map_state {O I : Type} {L : I → Type} {E : I → Type} [Wires O]
    (M : QMachine O (fun _ : Empty => Empty) OracleSpec.empty L E)
    (put : M.State → M.State) (q : QOp W ⊕ (Σ i, L i ↪ W))
    (s : M.State × DeviceState (Wires.card (W ⊕ O)) Ref Unit)
    (hs : (((M.host W).handle q).run (put s.1)) =
      Prod.map id put <$> (((M.host W).handle q).run s.1)) :
    QMachine.closedCall M W Ref q (Prod.map put id s) =
      (QMachine.closedCall M W Ref q s).map (Prod.map id (Prod.map put id)) := by
  unfold QMachine.closedCall
  change (ProbOracleComp.runWith _ (((M.host W).handle q).run (put s.1)) s.2).map _ = _
  rw [hs, ProbOracleComp.runWith_map, PMF.map_comp, PMF.map_comp]
  rfl

omit [Wires W] in
private theorem host_map_state {O I : Type} {L : I → Type} {E : I → Type}
    (M : QMachine O (fun _ : Empty => Empty) OracleSpec.empty L E)
    (put : M.State → M.State) (q : QOp W ⊕ (Σ i, L i ↪ W)) (s : M.State)
    (hs : ∀ i e, q = .inr ⟨i,e⟩ → ((M.handle i).run (put s)) =
      Prod.map id put <$> ((M.handle i).run s)) :
    (((M.host W).handle q).run (put s)) =
      Prod.map id put <$> (((M.host W).handle q).run s) := by
  rcases q with op | ⟨i,e⟩
  · rw [QMachine.host_handle_inl, QMachine.host_handle_inl, Functor.map_map]
    rfl
  · rw [QMachine.host_handle_inr, QMachine.host_handle_inr, hs _ _ rfl,
      ProbOracleComp.simulate_map]

omit [DecidableEq Sid] in
private theorem native_nontrigger (L : Layout P Sid a b) (sid : Sid)
    (init : ProbComp (RunState P Sid K V a b)) (bank : State P Sid → State P Sid)
    (fire : Fire P Sid K V)
    (q : _) (hq : firstKey (P := P) (K := K) (W := W) (a := a) (b := b) q = false)
    (s : Run P Sid K V W Ref a b) :
    rawOracle L sid init q (Prod.map (hide bank fire) id s) =
      (rawOracle L sid init q s).map (Prod.map id (Prod.map (hide bank fire) id)) := by
  rcases q with n | q
  · simp only [rawOracle, OracleComp.sumHandler, PMF.map_comp]
    rfl
  · refine closedCall_map_state (machine L sid init) (hide bank fire) q s ?_
    refine host_map_state (machine L sid init) (hide bank fire) q s.1 ?_
    intro p e he
    subst q
    rcases p with (⟨i,x⟩ | k) | g
    · by_cases hi : i ∈ WriteExecution.receiverCorrupt <;>
        simp [machine, StateT.run, hi, hide] <;> rfl
    · contradiction
    · cases g
      rcases s with ⟨⟨ot,g,before,oldFire⟩,ρ⟩
      cases before <;> rfl

omit [DecidableEq Sid] in
/-- In the shadow scheduler, choose the hidden bank and write continuation
after the adaptive prefix. The actual joint device state and dependent
continuation at the trigger are preserved. -/
theorem native_lazy_fire {U α : Type} (draw : PMF U)
    (L : Layout P Sid a b) (sid : Sid) (init : ProbComp (RunState P Sid K V a b))
    (bank : U → State P Sid → State P Sid) (fire : U → Fire P Sid K V)
    (s : Run P Sid K V W Ref a b)
    (Z : ProbOracleComp (Caller P K V W a b) α) :
    (draw.bind fun u =>
      (OracleComp.runWith (rawOracle L sid init) Z
        (Prod.map (hide (bank u) (fire u)) id s)).map Prod.fst) =
      afterPrefix (rawOracle L sid init) (rawOracle L sid init) draw
        (firstKey (P := P) (K := K) (W := W) (a := a) (b := b))
        (fun u => Prod.map (hide (bank u) (fire u)) id) Z s := by
  exact run_lazy_parameter (spec := Raw P K V W a b)
    (rawOracle (W := W) (Ref := Ref) L sid init)
    (rawOracle (W := W) (Ref := Ref) L sid init) draw
    (firstKey (P := P) (K := K) (W := W) (a := a) (b := b))
    (fun u => Prod.map (hide (bank u) (fire u)) id)
    (fun u => native_nontrigger L sid init (bank u) (fire u)) Z s

omit [DecidableEq Sid] in
/-- Reduce equality of two presampled families to equality of their
resumptions for every concrete key and reachable prefix state. The cut
itself makes no key activation in either family. -/
theorem native_lazy_eq {U₀ U₁ α : Type} (draw₀ : PMF U₀) (draw₁ : PMF U₁)
    (L : Layout P Sid a b) (sid : Sid) (init : ProbComp (RunState P Sid K V a b))
    (bank₀ : U₀ → State P Sid → State P Sid) (fire₀ : U₀ → Fire P Sid K V)
    (bank₁ : U₁ → State P Sid → State P Sid) (fire₁ : U₁ → Fire P Sid K V)
    (s : Run P Sid K V W Ref a b) (Z : ProbOracleComp (Caller P K V W a b) α)
    (h : ∀ (k : K) (e : Empty ↪ W) (t : Run P Sid K V W Ref a b)
      (cont : V → ProbOracleComp (Caller P K V W a b) α),
        let q : ℕ ⊕ QOp W ⊕ (Σ j, Lends P K a b j ↪ W) := .inr (.inr ⟨.inl (.inr k), e⟩)
        (draw₀.bind fun u =>
          (OracleComp.runWith (rawOracle L sid init)
            (PFunctor.FreeM.liftBind q cont) (Prod.map (hide (bank₀ u) (fire₀ u)) id t)).map Prod.fst) =
        (draw₁.bind fun u =>
          (OracleComp.runWith (rawOracle L sid init)
            (PFunctor.FreeM.liftBind q cont) (Prod.map (hide (bank₁ u) (fire₁ u)) id t)).map Prod.fst)) :
    (draw₀.bind fun u =>
      (OracleComp.runWith (rawOracle L sid init) Z
        (Prod.map (hide (bank₀ u) (fire₀ u)) id s)).map Prod.fst) =
    (draw₁.bind fun u =>
      (OracleComp.runWith (rawOracle L sid init) Z
        (Prod.map (hide (bank₁ u) (fire₁ u)) id s)).map Prod.fst) := by
  rw [native_lazy_fire draw₀ L sid init bank₀ fire₀ s Z,
    native_lazy_fire draw₁ L sid init bank₁ fire₁ s Z]
  unfold afterPrefix
  refine Cslib.Probability.PMF.bind_congr_on_support _ _ _ fun x hx => ?_
  have hk := (support_beforeCall (rawOracle L sid init)
    (firstKey (P := P) (K := K) (W := W) (a := a) (b := b)) (fun _ => True)
    (by intros; trivial) Z s trivial x hx).2
  rcases x with ⟨a | ⟨q, cont⟩, t⟩
  · rfl
  rcases q with _ | (_ | ⟨(⟨_,_⟩ | k) | _, e⟩)
  · contradiction
  · contradiction
  · contradiction
  · exact h k e t cont
  · contradiction

private theorem closedCall_pure {O I : Type} {L : I → Type} {E : I → Type} [Wires O]
    (M : QMachine O (fun _ : Empty => Empty) OracleSpec.empty L E)
    (i : I) (e : L i ↪ W) (s : M.State × DeviceState (Wires.card (W ⊕ O)) Ref Unit)
    (val : E i × M.State) (h : ((M.handle i).run s.1) = pure val) :
    QMachine.closedCall M W Ref (.inr ⟨i,e⟩) s = PMF.pure (val.1, val.2, s.2) := by
  rw [QMachine.closedCall_inr_eq_map, h, ProbOracleComp.runWith_pure, PMF.pure_map]

omit [DecidableEq Sid] in
/-- The saved key call performs the actual one-step scheduler activation.
It touches no device wires. -/
theorem key_step (L : Layout P Sid a b) (sid : Sid)
    (init : ProbComp (RunState P Sid K V a b)) (k : K) (e : Empty ↪ W)
    (s : Run P Sid K V W Ref a b) :
    rawOracle L sid init (.inr (.inr ⟨.inl (.inr k), e⟩)) s =
      let out := s.1.fire k s.1.g
      PMF.pure (out.1, ({s.1 with g := out.2, before := none}, s.2)) :=
  closedCall_pure (machine L sid init) (.inl (.inr k)) e s
    ((s.1.fire k s.1.g).1, {s.1 with g := (s.1.fire k s.1.g).2, before := none}) rfl

def denied (failure : V) (s : RunState P Sid K V a b) : Prop :=
  ∀ k, s.fire k s.g = (failure, s.g)

omit [DecidableEq Sid] in
private theorem machine_denied (L : Layout P Sid a b) (sid : Sid)
    (init : ProbComp (RunState P Sid K V a b)) (failure : V) :
    (machine L sid init).Preserves (denied failure) := by
  apply QMachine.Preserves.of_support
  rintro ((⟨i,x⟩ | k) | ⟨⟩) s hs out hout
  · by_cases hi : i ∈ WriteExecution.receiverCorrupt
    · simp only [machine, StateT.run, hi, ite_true] at hout
      have e : out = (none,s) := OracleComp.eq_of_mem_supportWith_pure hout
      rw [e]
      exact hs
    · simp only [machine, StateT.run, hi, ite_false] at hout
      have e : out = ((inputStep i x s.ot).1,{s with ot := (inputStep i x s.ot).2}) :=
        OracleComp.eq_of_mem_supportWith_pure hout
      rw [e]
      exact hs
  · simp only [machine, StateT.run, hs k] at hout
    have e : out = (failure,{s with before := none}) := OracleComp.eq_of_mem_supportWith_pure hout
    rw [e]
    exact hs
  · change out ∈ OracleComp.support
      (WriteExecution.evalOn (W := ReceiverShadow.Reg ⊕ Fin (a+b)) Function.Embedding.inr
        (xorGate (s.before.getD (answer L s.g))) >>= fun _ => pure ((),s)) at hout
    rw [OracleComp.mem_supportWith_bind_iff] at hout
    obtain ⟨_, _, hout⟩ := hout
    have e : out = ((),s) := OracleComp.eq_of_mem_supportWith_pure hout
    rw [e]
    exact hs

omit [DecidableEq Sid] in
private theorem closedCall_denied (L : Layout P Sid a b) (sid : Sid)
    (init : ProbComp (RunState P Sid K V a b)) (failure : V)
    (q : QOp W ⊕ (Σ i, Lends P K a b i ↪ W))
    (s : Run P Sid K V W Ref a b) (hs : denied failure s.1)
    (x : Caller P K V W a b q × Run P Sid K V W Ref a b)
    (hx : x ∈ (QMachine.closedCall (machine L sid init) W Ref q s).support) :
    denied failure x.2.1 := by
  rcases q with op | ⟨i,e⟩
  · erw [QMachine.closedCall_inl, PMF.mem_support_map_iff] at hx
    obtain ⟨y, _, rfl⟩ := hx
    exact hs
  · erw [QMachine.closedCall_inr_eq_map, PMF.mem_support_map_iff] at hx
    obtain ⟨y, hy, rfl⟩ := hx
    exact machine_denied L sid init failure i s.1 hs _ s.2 y hy

omit [DecidableEq Sid] in
/-- Once the write has been consumed, the controller's private continuation
can be discarded. Every later key request returns the same refusal. -/
theorem erase_denied {α : Type} (L : Layout P Sid a b) (sid : Sid)
    (init : ProbComp (RunState P Sid K V a b)) (failure : V)
    (s : Run P Sid K V W Ref a b) (hs : denied failure s.1)
    (Z : ProbOracleComp (Caller P K V W a b) α) :
    (OracleComp.runWith (rawOracle L sid init) Z s).map Prod.fst =
    (OracleComp.runWith (rawOracle L sid init) Z
      (Prod.map (hide id (fun _ g => (failure,g))) id s)).map Prod.fst := by
  let oracle := QMachine.closedCall (machine L sid init) W Ref
  let put : Run P Sid K V W Ref a b → Run P Sid K V W Ref a b :=
    Prod.map (hide id (fun _ g => (failure,g))) id
  change (ProbOracleComp.runWith oracle Z s).map Prod.fst =
    (ProbOracleComp.runWith oracle Z (put s)).map Prod.fst
  apply ProbOracleComp.runWith_map_fst_of_invariant oracle oracle put
    (fun t : Run P Sid K V W Ref a b => denied failure t.1) _ _ Z s hs
  · intro q t ht x u hu
    exact closedCall_denied L sid init failure q t ht (x,u) hu
  · intro q t ht
    rcases q with op | ⟨(⟨i,x⟩ | k) | g,e⟩
    · exact (native_nontrigger L sid init id (fun _ g => (failure,g)) (.inr (.inl op)) rfl t).symm
    · exact (native_nontrigger L sid init id (fun _ g => (failure,g))
        (.inr (.inr ⟨.inl (.inl (i,x)),e⟩)) rfl t).symm
    · have h₀ := key_step L sid init k e t
      have h₁ := key_step L sid init k e (put t)
      change (rawOracle L sid init (.inr (.inr ⟨.inl (.inr k),e⟩)) t).map _ =
        rawOracle L sid init (.inr (.inr ⟨.inl (.inr k),e⟩)) (put t)
      rw [h₀, h₁, ht k]
      dsimp only
      erw [PMF.pure_map]
      rcases t with ⟨⟨ot,g,before,f⟩,ρ⟩
      cases before <;> rfl
    · exact (native_nontrigger L sid init id (fun _ g => (failure,g))
        (.inr (.inr ⟨.inr g,e⟩)) rfl t).symm

section Receiver

open ReceiverHybridSource QromOT.BatchOTq.Receiver.Bind
local notation "𝒰" => Cslib.Probability.PMF.uniformOfFintype

variable {α : Type}

/-- The hash-source carrier differs only in the target session's bind domain. -/
def shadowBank (sid : Sid) (coins : SendCoins P) (G : P.BindTable)
    (g : State P Sid) : State P Sid :=
  {g with tables := shadowSplice g.tables sid coins.η G}

/-- The actual trusted operation gates release of the reply. The packet is
computed from the session's shared main table and the sender's fixed coins. -/
def receiverFireBy (sid : Sid) (packet : State P Sid → P.Flight1 → P.Packet)
    (release : P.Flight1 → P.Packet → BitVec P.wb → V) (failure : V)
    (digest : P.Packet → BitVec P.wb) : Fire P Sid P.Flight1 V :=
  fun k g =>
    let pkt := packet g k
    let h := digest pkt
    let out := installFresh g sid (.receiver pkt h)
    (if out.1 then release k pkt h else failure, out.2)

private theorem install_receiver (g : State P Sid) (sid : Sid) (pkt : P.Packet) (d : BitVec P.wb) :
    installFresh g sid (.receiver pkt d) =
      if g.registered sid = none then
        let reg := Function.update g.registered sid (some .receiver)
        if g.spent sid then (false,{g with registered := reg})
        else (true,{ g with
          registered := reg
          spent := Function.update g.spent sid true
          tables := Function.update g.tables sid ((Batch.receiver pkt d).apply (g.tables sid)) })
      else (false,g) := by
  cases hr : g.registered sid <;> cases hf : g.spent sid <;>
    simp [installFresh, register, program, Batch.role, hr, hf]

private theorem receiverFire_denies (sid : Sid) (packet : State P Sid → P.Flight1 → P.Packet)
    (release : P.Flight1 → P.Packet → BitVec P.wb → V) (failure : V)
    (digest : P.Packet → BitVec P.wb) (k : P.Flight1) (g : State P Sid) :
    let fire := receiverFireBy sid packet release failure digest
    let next := (fire k g).2
    ∀ k', fire k' next = (failure,next) := by
  change ∀ k', receiverFireBy sid packet release failure digest k'
    (receiverFireBy sid packet release failure digest k g).2 = _
  intro k'
  have reg (pkt : P.Packet) (d : BitVec P.wb) :
      ((installFresh g sid (.receiver pkt d)).2.registered sid).isSome := by
    cases hr : g.registered sid <;> cases hf : g.spent sid <;>
      simp [install_receiver, hr, hf]
  unfold receiverFireBy
  dsimp only
  rw [installFresh_duplicate _ _ _ (reg _ _)]
  rfl

/-- A subsequent continuation cannot distinguish the consumed write source.
The native key handler has already made its full state update before the
caller can use its reply. -/
private theorem resume_receiverFire (L : Layout P Sid a b) (sid : Sid)
    (init : ProbComp (RunState P Sid P.Flight1 V a b)) (coins : SendCoins P)
    (packet : State P Sid → P.Flight1 → P.Packet)
    (release : P.Flight1 → P.Packet → BitVec P.wb → V) (failure : V)
    (digest : P.Packet → BitVec P.wb) (G : P.BindTable) (k : P.Flight1) (e : Empty ↪ W)
    (t : Run P Sid P.Flight1 V W Ref a b)
    (cont : V → ProbOracleComp (Caller P P.Flight1 V W a b) α) :
    let fire := receiverFireBy sid packet release failure digest
    let s := Prod.map (hide (shadowBank sid coins G) fire) id t
    let q : ℕ ⊕ QOp W ⊕ (Σ j, Lends P P.Flight1 a b j ↪ W) := .inr (.inr ⟨.inl (.inr k),e⟩)
    let out := fire k s.1.g
    let finish := (cont out.1)
    (OracleComp.runWith (rawOracle L sid init) (PFunctor.FreeM.liftBind q cont) s).map Prod.fst =
      (OracleComp.runWith (rawOracle L sid init) finish
        ({t.1 with g := out.2, before := none, fire := fun _ g => (failure,g)},t.2)).map Prod.fst := by
  dsimp only
  change ((rawOracle L sid init (.inr (.inr ⟨.inl (.inr k),e⟩)) _).bind
    (fun x => OracleComp.runWith (rawOracle L sid init) (cont x.1) x.2)).map Prod.fst = _
  rw [key_step L sid init k e, PMF.pure_bind]
  apply erase_denied L sid init failure
  exact receiverFire_denies sid packet release failure digest k _

private theorem install_idempotent_at_write (g : State P Sid) (sid : Sid)
    (pkt : P.Packet) (d : BitVec P.wb) (fresh : g.registered sid = none) (unused : g.spent sid = false) :
    let c := Batch.receiver pkt d
    installFresh {g with tables := Function.update g.tables sid (c.apply (g.tables sid))} sid c =
      installFresh g sid c := by
  dsimp only
  rw [install_receiver, install_receiver]
  simp [fresh, unused, Batch.apply, Function.update_idem]

/-- Once the adaptive key and the earlier view are fixed, the conditional
write kernel has exactly the law of an independent digest draw. Rejection
is independent of the digest and retains the same visible table. -/
private theorem receiverFire_resample (sid : Sid) (coins : SendCoins P)
    (packet : State P Sid → P.Flight1 → P.Packet)
    (hsalt : ∀ g k, (packet g k).1 = coins.η)
    (hshadow : ∀ G g k, packet (shadowBank sid coins G g) k = packet g k)
    (release : P.Flight1 → P.Packet → BitVec P.wb → V) (failure : V)
    (k : P.Flight1) (g : State P Sid) (masked : Bool)
    (observe : V × State P Sid → PMF α) :
    ((𝒰 P.BindTable).bind fun G =>
      observe (receiverFireBy sid packet release failure G k (if masked then shadowBank sid coins G g else g))) =
    ((𝒰 P.BindTable).bind fun G => (𝒰 (BitVec P.wb)).bind fun h =>
      observe (receiverFireBy sid packet release failure (fun _ => h) k
        (if masked then shadowBank sid coins G g else g))) := by
  let bnk := fun G : P.BindTable => if masked then shadowBank sid coins G g else g
  let pkt := packet g k
  have pkt_eq (G : P.BindTable) : packet (bnk G) k = pkt := by
    cases masked <;> simp [bnk,pkt,hshadow]
  change ((𝒰 P.BindTable).bind fun G =>
    observe (receiverFireBy sid packet release failure G k (bnk G))) =
    ((𝒰 P.BindTable).bind fun G => (𝒰 (BitVec P.wb)).bind fun h =>
    observe (receiverFireBy sid packet release failure (fun _ => h) k (bnk G)))
  simp only [receiverFireBy, pkt_eq]
  by_cases fresh : g.registered sid = none
  · by_cases unused : g.spent sid = false
    · have hid (G : P.BindTable) (h : BitVec P.wb) :
          installFresh (bnk (Function.update G pkt h)) sid (.receiver pkt h) =
          installFresh (bnk G) sid (.receiver pkt h) := by
        cases masked with
        | false => rfl
        | true =>
          change installFresh (shadowBank sid coins (Function.update G pkt h) g) sid (.receiver pkt h) = _
          unfold shadowBank
          rw [shadowSplice_update g.tables sid coins.η G pkt (hsalt g k) h]
          exact install_idempotent_at_write (shadowBank sid coins G g) sid pkt h fresh unused
      have law := unif_point_resample pkt (fun G h =>
        let out := installFresh (bnk G) sid (.receiver pkt h)
        observe (if out.1 then release k pkt h else failure, out.2))
      simpa only [hid] using law
    · have spent : g.spent sid = true := by cases hg : g.spent sid <;> simp_all
      have law (G : P.BindTable) (h : BitVec P.wb) : installFresh (bnk G) sid (.receiver pkt h) =
          (false,{ bnk G with registered := Function.update g.registered sid (some .receiver) }) := by
        cases masked <;> simp [install_receiver, bnk, shadowBank, fresh, spent]
      simp only [law, Bool.false_eq_true, ite_false, PMF.bind_const]
  · have law (G : P.BindTable) (h : BitVec P.wb) :
        installFresh (bnk G) sid (.receiver pkt h) = (false,bnk G) := by
      cases masked <;> simp [install_receiver, bnk, shadowBank, fresh]
    simp only [law, Bool.false_eq_true, ite_false, PMF.bind_const]

/-- Exact adaptive middle step for the native scheduler. Any earlier
measurements may determine the key request. The fresh digest is selected
only after saving that request and the rest of the adaptive program. -/
theorem adaptive_middle_by (L : Layout P Sid a b) (sid : Sid)
    (init : ProbComp (RunState P Sid P.Flight1 V a b)) (coins : SendCoins P)
    (packet : State P Sid → P.Flight1 → P.Packet)
    (hsalt : ∀ g k, (packet g k).1 = coins.η)
    (hshadow : ∀ G g k, packet (shadowBank sid coins G g) k = packet g k)
    (release : P.Flight1 → P.Packet → BitVec P.wb → V) (failure : V)
    (s : Run P Sid P.Flight1 V W Ref a b)
    (Z : ProbOracleComp (Caller P P.Flight1 V W a b) α) :
    ((𝒰 P.BindTable).bind fun G =>
      (OracleComp.runWith (rawOracle L sid init) Z
        (Prod.map (hide (shadowBank sid coins G) (receiverFireBy sid packet release failure G)) id s)).map Prod.fst) =
    ((𝒰 (P.BindTable × BitVec P.wb)).bind fun Gd =>
      (OracleComp.runWith (rawOracle L sid init) Z
        (Prod.map (hide (shadowBank sid coins Gd.1)
          (receiverFireBy sid packet release failure (fun _ => Gd.2))) id s)).map Prod.fst) := by
  apply native_lazy_eq (𝒰 P.BindTable) (𝒰 (P.BindTable × BitVec P.wb)) L sid init
    (shadowBank sid coins) (receiverFireBy sid packet release failure)
    (fun Gd => shadowBank sid coins Gd.1) (fun Gd => receiverFireBy sid packet release failure (fun _ => Gd.2))
    s Z
  intro k e t cont
  dsimp only
  simp only [resume_receiverFire L sid init coins packet release failure]
  let observe := fun out : V × State P Sid =>
    (OracleComp.runWith (rawOracle L sid init) (cont out.1)
      ({t.1 with g := out.2, before := none, fire := fun _ g => (failure,g)}, t.2)).map Prod.fst
  exact (receiverFire_resample sid coins packet hsalt hshadow release failure k t.1.g t.1.before.isSome observe).trans
    (uniform_prod_bind (fun p => observe
      (receiverFireBy sid packet release failure (fun _ => p.2) k
        (if t.1.before.isSome then shadowBank sid coins p.1 t.1.g else t.1.g)))).symm

abbrev receiverFire (sid : Sid) (coins : SendCoins P) :=
  receiverFireBy (V := V) sid (fun g k => Sender.packet (g.tables sid).main coins k)

theorem adaptive_middle (L : Layout P Sid a b) (sid : Sid)
    (init : ProbComp (RunState P Sid P.Flight1 V a b)) (coins : SendCoins P)
    (release : P.Flight1 → P.Packet → BitVec P.wb → V) (failure : V)
    (s : Run P Sid P.Flight1 V W Ref a b)
    (Z : ProbOracleComp (Caller P P.Flight1 V W a b) α) :
    ((𝒰 P.BindTable).bind fun G =>
      (OracleComp.runWith (rawOracle L sid init) Z
        (Prod.map (hide (shadowBank sid coins G) (receiverFire sid coins release failure G)) id s)).map Prod.fst) =
    ((𝒰 (P.BindTable × BitVec P.wb)).bind fun Gd =>
      (OracleComp.runWith (rawOracle L sid init) Z
        (Prod.map (hide (shadowBank sid coins Gd.1)
          (receiverFire sid coins release failure (fun _ => Gd.2))) id s)).map Prod.fst) :=
  adaptive_middle_by L sid init coins _ (fun _ _ => rfl)
    (fun G g k => by simp [shadowBank, shadowSplice]) release failure s Z

/-- Exact adaptive resampling when the private tape already determines the
packet as a function of the eventual keys. -/
theorem adaptive_middle_fixed_packet (L : Layout P Sid a b) (sid : Sid)
    (init : ProbComp (RunState P Sid P.Flight1 V a b)) (coins : SendCoins P)
    (packet : P.Flight1 → P.Packet) (hsalt : ∀ k, (packet k).1 = coins.η)
    (release : P.Flight1 → P.Packet → BitVec P.wb → V) (failure : V)
    (s : Run P Sid P.Flight1 V W Ref a b)
    (Z : ProbOracleComp (Caller P P.Flight1 V W a b) α) :
    ((𝒰 P.BindTable).bind fun G =>
      (OracleComp.runWith (rawOracle L sid init) Z
        (Prod.map (hide (shadowBank sid coins G)
          (receiverFireBy sid (fun _ => packet) release failure G)) id s)).map Prod.fst) =
    ((𝒰 (P.BindTable × BitVec P.wb)).bind fun Gd =>
      (OracleComp.runWith (rawOracle L sid init) Z
        (Prod.map (hide (shadowBank sid coins Gd.1)
          (receiverFireBy sid (fun _ => packet) release failure (fun _ => Gd.2))) id s)).map Prod.fst) :=
  adaptive_middle_by L sid init coins (fun _ => packet) (fun _ k => hsalt k)
    (fun _ _ _ => rfl) release failure s Z

end Receiver
end Native
end QromOT.BatchOT.Global.ReceiverLazyWrite
