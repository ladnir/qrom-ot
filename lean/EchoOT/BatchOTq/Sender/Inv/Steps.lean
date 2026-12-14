module

public import EchoOT.BatchOTq.Sender.Outer
public import EchoOT.BatchOTq.Receiver.Statement
public import CslibFrontier.Crypto.Protocols.UC.Quantum.QueryCoupling
public import CslibFrontier.Languages.Probabilistic.Oracle.Support
public import CslibFrontier.Languages.Probabilistic.Oracle.QueryCount

/-!
# The transitions of `coreHandle`, classified

Every activation of the core handler `coreHandle scfg kn` (the handler of `SFix kn cfg`, and of
`SOuter` on the core) is one of three kinds (`coreHandle_cases`):

* **quiet**: every possible result is a core that differs from the starting core at most in the
  choice `σ` and the injected flight `sOut` (`Calm`), or the result of `front1`, or a flight-6
  result (`done`); the activation calls the packet hash only at a forwarded `query`;
* **flight 3**: the activation is `callH (extract h)`, then the sample of `front3 c₀ h e`;
* **the decision**: the activation is `callH (read f4.1)`, then the sample of
  `decision scfg kn c₀ h f4 σ y`.

Here `c₀` is the core with `sOut` set to the injected flight (`Calm c c₀`). The possible results of
`front3` are `front3Post` (`front3_support`) and those of the decision are `decCore` with a phase
past the decision, a reply and a `fin` (`decision_support`).

## Main definitions

* `isPre`: the phases before the decision; `Calm`, `Quiet`, `Step`.
* `front3Post`, `decCore`, `decRest`: the closed forms of `front3` and `decision`.
* `hashCall`, `callCost`: the hash call of an activation and its cost.

## Main results

* `recvStep_cases`, `netStepC_cases`, `netAct_cases`, `coreHandle_cases`.
* `coreHandle_step`: every possible result of an activation is a `Step` of the core.
* `coreHandle_cost`: the packet-hash cost of an activation.
-/

@[expose] public section

namespace EchoOT.BatchOTq.Sender.Inv

open EchoOT.BatchOT EchoOT.BatchOTq EchoOT.BatchOTq.Sender EchoOT.BatchOT.CorruptSender
  EchoOT.BatchOT.CorruptSender.Proofs Cslib Cslib.Quantum Cslib.Crypto.Protocols.UC
  Cslib.Crypto.Protocols.UC.Quantum

variable {P : Params}

/-! ### Possible results -/

section Support

variable {ι α β : Type} {spec : OracleSpec ι}

theorem mem_support_bind' {p : OracleComp spec α} {f : α → OracleComp spec β} {b : β}
    (h : b ∈ OracleComp.support (p >>= f)) : ∃ a, b ∈ OracleComp.support (f a) := by
  obtain ⟨a, -, hb⟩ := OracleComp.mem_supportWith_bind_iff.mp h
  exact ⟨a, hb⟩

theorem mem_support_pure' {a b : α} (h : b ∈ OracleComp.support (pure a : OracleComp spec α)) :
    b = a :=
  h

theorem mem_support_sample' {Query : Type} {spec' : Query → Type} {p : ProbComp α} {a : α}
    (h : a ∈ OracleComp.support (ProbOracleComp.sample (spec := spec') p)) :
    a ∈ OracleComp.support p := by
  rw [ProbOracleComp.support_sample, ProbComp.support_eval] at h
  exact h

end Support

/-! ### Phases and calm steps -/

/-- The phases before the decision: `start`, `wait2`, `wait4 h`. -/
def isPre : RPhase P → Bool
  | .start => true
  | .wait2 => true
  | .wait4 _ => true
  | _ => false

/-- `c'` differs from `c` at most in the choice and the corrupted sender's injected flight. -/
def Calm (c c' : Core P) : Prop :=
  ∃ (σ : Option P.Choice) (sOut : Option (Flight P)), c' = { c with σ := σ, sOut := sOut }

theorem Calm.refl (c : Core P) : Calm c c :=
  ⟨c.σ, c.sOut, rfl⟩

theorem Calm.trans {c c₀ c' : Core P} (h₀ : Calm c c₀) (h₁ : Calm c₀ c') : Calm c c' := by
  obtain ⟨σ, s, rfl⟩ := h₀
  obtain ⟨σ', s', rfl⟩ := h₁
  exact ⟨σ', s', rfl⟩

/-- The choice-only update of the party port is calm. -/
theorem inputCore_calm (x : BatchInput P) (c : Core P) : Calm c (inputCore x c).2 := by
  unfold inputCore
  split
  · split
    · exact ⟨_, c.sOut, rfl⟩
    · exact Calm.refl c
  · exact Calm.refl c
  · exact Calm.refl c

/-! ### Closed forms of flight 3 and of the decision -/

open Classical in
/-- The core after flight 3, on the digest `h`, the extracted `e` and the drawn slot `v`. -/
noncomputable def front3Post (c : Core P) (h : P.Flight2) (e : Option P.Packet)
    (v : Option P.Table) : Core P :=
  { c with
    T := refreshT c.ρ c.T v
    vS := .off
    cut := some (h, e)
    flag₁ := c.flag₁ ||
      decide (ZeroAt (refreshT c.ρ c.T v) c.ρ c.coins e ∨ SepAt (refreshT c.ρ c.T v) c.ρ c.coins e)
    phase := .wait4 h
    out := some (.f3 c.ρ) }

theorem front3_eq [Nonempty P.Table] (c : Core P) (h : P.Flight2) (e : Option P.Packet) :
    front3 c h e = drawSlice c.vS >>= fun v => pure (some (.f3 c.ρ), front3Post c h e v) :=
  rfl

/-- The possible results of flight 3. -/
theorem front3_support [Nonempty P.Table] (c : Core P) (h : P.Flight2) (e : Option P.Packet)
    (r : NetR P × Core P) (hr : r ∈ OracleComp.support (front3 c h e)) :
    ∃ v, r = (some (.f3 c.ρ), front3Post c h e v) := by
  rw [front3_eq] at hr
  obtain ⟨v, hv⟩ := mem_support_bind' hr
  exact ⟨v, mem_support_pure' hv⟩

open Classical in
/-- The core at the decision after the draws `b`, `ab`, before the back end: `c₁` of
`decision`. -/
noncomputable def decCore (c : Core P) (h : P.Flight2) (f4 : P.Flight4) (y : BitVec P.wb)
    (b : P.Row → ZMod 2) (ab : P.OutSeed) : Core P :=
  { c with
    b := some b
    ab := some ab
    dec := some (f4, y)
    mark := c.mark || decide (y = h ∧ c.eS ≠ some f4.1)
    flag₁ := c.flag₁ || decide (ZeroAt c.T c.ρ c.coins c.eS ∨ SepAt c.T c.ρ c.coins c.eS)
    flag₂ := c.flag₂ || decide (RankAt c.T c.ρ c.coins b ab (some f4)) }

open Classical in
/-- The back end of the decision after the draws `b`, `ab`. -/
noncomputable def decRest [Nonempty P.OutSeed] (scfg : SimConfig P) (kn : Knobs) (c : Core P)
    (h : P.Flight2) (f4 : P.Flight4) (σ : P.Choice) (y : BitVec P.wb) (b : P.Row → ZMod 2)
    (ab : P.OutSeed) : ProbComp (NetR P × Core P) :=
  match kn.back with
  | .honest => pure (honestDecide (decCore c h f4 y b ab) (c.sc b ab).recv kn.consistent h f4 σ y)
  | .sim => simDecide scfg (decCore c h f4 y b ab) (c.sc b ab) kn.consistent h f4 y
  | .mixed =>
    if badAt (decCore c h f4 y b ab).T (c.sc b ab) (some f4) then
      simDecide scfg (decCore c h f4 y b ab) (c.sc b ab) kn.consistent h f4 y
    else pure (honestDecide (decCore c h f4 y b ab) (c.sc b ab).recv kn.consistent h f4 σ y)

theorem decision_eq [Nonempty P.OutSeed] (scfg : SimConfig P) (kn : Knobs) (c : Core P)
    (h : P.Flight2) (f4 : P.Flight4) (σ : P.Choice) (y : BitVec P.wb) :
    decision scfg kn c h f4 σ y =
      drawOpt c.b >>= fun b => drawOpt c.ab >>= fun ab => decRest scfg kn c h f4 σ y b ab :=
  rfl

/-- The honest back end changes the phase (past the decision) and the outgoing flight only. -/
theorem honestDecide_snd (c₁ : Core P) (rc : RecvCoins P) (cons : Bool) (h : P.Flight2)
    (f4 : P.Flight4) (σ : P.Choice) (y : BitVec P.wb) :
    ∃ ph o, (honestDecide c₁ rc cons h f4 σ y).2 = { c₁ with phase := ph, out := o } ∧
      isPre ph = false := by
  unfold honestDecide
  split
  · exact ⟨_, _, rfl, rfl⟩
  · exact ⟨.aborted, c₁.out, rfl, rfl⟩

/-- The simulator's back end changes the phase (past the decision), the outgoing flight and
`fin` only. -/
theorem simDecide_support (scfg : SimConfig P) (c₁ : Core P) (s : SimCoins P) (cons : Bool)
    (h : P.Flight2) (f4 : P.Flight4) (y : BitVec P.wb) (r : NetR P × Core P)
    (hr : r ∈ OracleComp.support (simDecide scfg c₁ s cons h f4 y)) :
    ∃ ph o fi, r.2 = { c₁ with phase := ph, out := o, fin := fi } ∧ isPre ph = false := by
  unfold simDecide at hr
  split at hr
  · obtain ⟨u, hu⟩ := mem_support_bind' hr
    rw [mem_support_pure' hu]
    exact ⟨_, _, _, rfl, rfl⟩
  · rw [mem_support_pure' hr]
    exact ⟨.aborted, c₁.out, c₁.fin, rfl, rfl⟩

/-- The possible results of the back end of the decision. -/
theorem decRest_support [Nonempty P.OutSeed] (scfg : SimConfig P) (kn : Knobs) (c : Core P)
    (h : P.Flight2) (f4 : P.Flight4) (σ : P.Choice) (y : BitVec P.wb) (b : P.Row → ZMod 2)
    (ab : P.OutSeed) (r : NetR P × Core P)
    (hr : r ∈ OracleComp.support (decRest scfg kn c h f4 σ y b ab)) :
    ∃ ph o fi, r.2 = { decCore c h f4 y b ab with phase := ph, out := o, fin := fi } ∧
      isPre ph = false := by
  have honest : ∀ r, r ∈ OracleComp.support (pure (honestDecide (decCore c h f4 y b ab)
      (c.sc b ab).recv kn.consistent h f4 σ y) : ProbComp (NetR P × Core P)) →
      ∃ ph o fi, r.2 = { decCore c h f4 y b ab with phase := ph, out := o, fin := fi } ∧
        isPre ph = false := fun r hr => by
    rw [mem_support_pure' hr]
    obtain ⟨ph, o, he, hp⟩ := honestDecide_snd (decCore c h f4 y b ab) (c.sc b ab).recv
      kn.consistent h f4 σ y
    exact ⟨ph, o, (decCore c h f4 y b ab).fin, he, hp⟩
  unfold decRest at hr
  split at hr
  · exact honest r hr
  · exact simDecide_support scfg _ _ _ h f4 y r hr
  · split at hr
    · exact simDecide_support scfg _ _ _ h f4 y r hr
    · exact honest r hr

/-- **The possible results of the decision**: `decCore` after the draws, with a phase past the
decision, an outgoing flight and `fin`. -/
theorem decision_support [Nonempty P.OutSeed] (scfg : SimConfig P) (kn : Knobs) (c : Core P)
    (h : P.Flight2) (f4 : P.Flight4) (σ : P.Choice) (y : BitVec P.wb) (r : NetR P × Core P)
    (hr : r ∈ OracleComp.support (decision scfg kn c h f4 σ y)) :
    ∃ b ab ph o fi, r.2 = { decCore c h f4 y b ab with phase := ph, out := o, fin := fi } ∧
      isPre ph = false := by
  rw [decision_eq] at hr
  obtain ⟨b, hb⟩ := mem_support_bind' hr
  obtain ⟨ab, hab⟩ := mem_support_bind' hb
  obtain ⟨ph, o, fi, he, hp⟩ := decRest_support scfg kn c h f4 σ y b ab r hab
  exact ⟨b, ab, ph, o, fi, he, hp⟩

/-- Flight 6 leaves the core, or sets the phase to `done`. -/
theorem flight6Core_snd (c : Core P) (lab : P.Row → P.L) (σ : P.Choice) (f6 : P.Flight6) :
    (flight6Core c lab σ f6).2 = c ∨ ∃ o, (flight6Core c lab σ f6).2 = { c with phase := .done o }
        := by
  unfold flight6Core
  split
  · exact Or.inr ⟨_, rfl⟩
  · split
    · split
      · exact Or.inr ⟨_, rfl⟩
      · exact Or.inl rfl
    · exact Or.inl rfl

/-! ### The cases of a network activation -/

section Cases

variable [Nonempty P.Table] [Nonempty P.OutSeed] (scfg : SimConfig P) (kn : Knobs)

/-- **The receiver processing a flight**: ignored, flight 3, the decision, or flight 6. -/
theorem recvStep_cases (c : Core P) (m : Flight P) :
    (recvCall c m = .idle ∧ ∀ a, recvStep scfg kn c m a = pure (none, c)) ∨
    (∃ h, c.phase = .wait2 ∧ recvCall c m = .extract h ∧
      ∀ a, recvStep scfg kn c m a = front3 c h a.1) ∨
    (∃ h f4 σ, c.phase = .wait4 h ∧ c.σ = some σ ∧ recvCall c m = .read f4.1 ∧
      ∀ a, recvStep scfg kn c m a = decision scfg kn c h f4 σ a.2) ∨
    (∃ lab f6 σ, c.phase = .wait6 lab ∧ c.σ = some σ ∧ recvCall c m = .idle ∧
      ∀ a, recvStep scfg kn c m a = pure (flight6Core c lab σ f6)) := by
  obtain ⟨T, pr, vS, n, b, k, K, ρ, ab, σ, ph, out, sOut, cut, dec, mark, fl₁, fl₂, fin⟩ := c
  cases ph <;> cases m <;> cases σ <;>
    first
    | exact Or.inl ⟨rfl, fun _ => rfl⟩
    | exact Or.inr (Or.inl ⟨_, rfl, rfl, fun _ => rfl⟩)
    | exact Or.inr (Or.inr (Or.inl ⟨_, _, _, rfl, rfl, rfl, fun _ => rfl⟩))
    | exact Or.inr (Or.inr (Or.inr ⟨_, _, _, rfl, rfl, rfl, fun _ => rfl⟩))

/-- **A classical network activation, by cases**: calm (with no hash call), flight 1, flight 3,
the decision, or flight 6. -/
theorem netStepC_cases (c : Core P) (q : NetQ P) :
    (∃ c', Calm c c' ∧ netCall c q = .idle ∧ ∀ a, ∃ y, netStepC scfg kn c q a = pure (y, c')) ∨
    (c.phase = .start ∧ netCall c q = .idle ∧ ∀ a, netStepC scfg kn c q a = pure (front1 c)) ∨
    (∃ c' h, Calm c c' ∧ c.phase = .wait2 ∧ netCall c q = .extract h ∧
      ∀ a, netStepC scfg kn c q a = front3 c' h a.1) ∨
    (∃ c' h f4 σ, Calm c c' ∧ c.phase = .wait4 h ∧ c.σ = some σ ∧ netCall c q = .read f4.1 ∧
      ∀ a, netStepC scfg kn c q a = decision scfg kn c' h f4 σ a.2) ∨
    (∃ c' lab f6 σ, Calm c c' ∧ c.phase = .wait6 lab ∧ c.σ = some σ ∧ netCall c q = .idle ∧
      ∀ a, netStepC scfg kn c q a = pure (flight6Core c' lab σ f6)) := by
  -- The receiver processing `m` from the core `c₀`, calm with `c` and in the same phase.
  have recv : ∀ (c₀ : Core P) (m : Flight P), Calm c c₀ → c₀.phase = c.phase → c₀.σ = c.σ →
      netCall c q = recvCall c₀ m → (∀ a, netStepC scfg kn c q a = recvStep scfg kn c₀ m a) →
      (∃ c', Calm c c' ∧ netCall c q = .idle ∧ ∀ a, ∃ y, netStepC scfg kn c q a = pure (y, c')) ∨
      (c.phase = .start ∧ netCall c q = .idle ∧ ∀ a, netStepC scfg kn c q a = pure (front1 c)) ∨
      (∃ c' h, Calm c c' ∧ c.phase = .wait2 ∧ netCall c q = .extract h ∧
        ∀ a, netStepC scfg kn c q a = front3 c' h a.1) ∨
      (∃ c' h f4 σ, Calm c c' ∧ c.phase = .wait4 h ∧ c.σ = some σ ∧ netCall c q = .read f4.1 ∧
        ∀ a, netStepC scfg kn c q a = decision scfg kn c' h f4 σ a.2) ∨
      (∃ c' lab f6 σ, Calm c c' ∧ c.phase = .wait6 lab ∧ c.σ = some σ ∧ netCall c q = .idle ∧
        ∀ a, netStepC scfg kn c q a = pure (flight6Core c' lab σ f6)) := by
    intro c₀ m hc hph hσ hcall hstep
    rcases recvStep_cases scfg kn c₀ m with ⟨hi, hs⟩ | ⟨h, h2, hi, hs⟩ | ⟨h, f4, σ, h4, hσ', hi, hs⟩
        |
      ⟨lab, f6, σ, h6, hσ', hi, hs⟩
    · exact Or.inl ⟨c₀, hc, hcall.trans hi, fun a => ⟨none, (hstep a).trans (hs a)⟩⟩
    · exact Or.inr (Or.inr (Or.inl ⟨c₀, h, hc, hph ▸ h2, hcall.trans hi,
        fun a => (hstep a).trans (hs a)⟩))
    · exact Or.inr (Or.inr (Or.inr (Or.inl ⟨c₀, h, f4, σ, hc, hph ▸ h4, hσ ▸ hσ', hcall.trans hi,
        fun a => (hstep a).trans (hs a)⟩)))
    · exact Or.inr (Or.inr (Or.inr (Or.inr ⟨c₀, lab, f6, σ, hc, hph ▸ h6, hσ ▸ hσ',
        hcall.trans hi, fun a => (hstep a).trans (hs a)⟩)))
  obtain ⟨T, pr, vS, n, b, k, K, ρ, ab, σ, ph, out, sOut, cut, dec, mark, fl₁, fl₂, fin⟩ := c
  rcases q with i | i | ⟨i, m⟩ | cq
  · fin_cases i
    · exact Or.inl ⟨_, Calm.refl _, rfl, fun _ => ⟨none, rfl⟩⟩
    · cases ph
      · exact Or.inr (Or.inl ⟨rfl, rfl, fun _ => rfl⟩)
      all_goals
        cases sOut with
        | none => exact Or.inl ⟨_, Calm.refl _, rfl, fun _ => ⟨none, rfl⟩⟩
        | some m => exact recv _ m (Calm.refl _) rfl rfl rfl fun _ => rfl
  · exact Or.inl ⟨_, Calm.refl _, rfl, fun _ => ⟨_, rfl⟩⟩
  · fin_cases i
    · exact recv _ m ⟨σ, some m, rfl⟩ rfl rfl rfl fun _ => rfl
    · exact Or.inl ⟨_, Calm.refl _, rfl, fun _ => ⟨none, rfl⟩⟩
  · exact Or.inl ⟨_, Calm.refl _, rfl, fun _ => ⟨none, rfl⟩⟩

/-- The possible results of a quiet activation: calm, flight 1, or flight 6. -/
def Quiet (c c' : Core P) : Prop :=
  Calm c c' ∨ (c.phase = .start ∧ c' = (front1 c).2) ∨
    ∃ c₀ lab o, Calm c c₀ ∧ c.phase = .wait6 lab ∧ c' = { c₀ with phase := .done o }

/-- A classical network activation is the hash call, then the sample of the step. -/
theorem netAct_eq {V : Type} (q : NetQ P) (c : Core P) (call : HCall P)
    (F : HAns P → ProbComp (NetR P × Core P)) (hcall : netCall c q = call)
    (hstep : ∀ a, netStepC scfg kn c q a = F a) :
    netAct scfg kn q c (V := V) =
      callH call >>= fun a => ProbOracleComp.sample (F a) >>= fun r =>
        pure ((.inr r.1 : RoutedNetR (OTOutput P.Output) (NetR P)), r.2) := by
  unfold netAct
  simp only [hcall, hstep]

omit [Nonempty P.Table] [Nonempty P.OutSeed] in
/-- The possible results of an activation of the shape of `netAct`. -/
theorem shape_support {V : Type} (call : HCall P) (F : HAns P → ProbComp (NetR P × Core P))
    {ρ : Type} (w : NetR P → ρ) (x : ρ × Core P)
    (hx : x ∈ OracleComp.support (callH (V := V) call >>= fun a => ProbOracleComp.sample (F a) >>=
      fun r => pure (w r.1, r.2))) :
    ∃ a, ∃ r ∈ OracleComp.support (F a), x.2 = r.2 := by
  obtain ⟨a, ha⟩ := mem_support_bind' hx
  obtain ⟨r, hr', hr⟩ := OracleComp.mem_supportWith_bind_iff.mp ha
  rw [mem_support_pure' hr]
  exact ⟨a, r, mem_support_sample' hr', rfl⟩

/-- **A classical network activation, by cases**: quiet with no hash call, flight 3 (extraction),
or the decision (read). -/
theorem netAct_cases {V : Type} (q : NetQ P) (c : Core P) :
    ((∀ x ∈ OracleComp.support (netAct scfg kn q c (V := V)), Quiet c x.2) ∧
      netCall c q = .idle) ∨
    (∃ c₀ h, Calm c c₀ ∧ c.phase = .wait2 ∧ netCall c q = .extract h ∧
      netAct scfg kn q c (V := V) = callH (.extract h) >>= fun a =>
        ProbOracleComp.sample (front3 c₀ h a.1) >>= fun r =>
          pure ((.inr r.1 : RoutedNetR (OTOutput P.Output) (NetR P)), r.2)) ∨
    (∃ c₀ h f4 σ, Calm c c₀ ∧ c.phase = .wait4 h ∧ c.σ = some σ ∧ netCall c q = .read f4.1 ∧
      netAct scfg kn q c (V := V) = callH (.read f4.1) >>= fun a =>
        ProbOracleComp.sample (decision scfg kn c₀ h f4 σ a.2) >>= fun r =>
          pure ((.inr r.1 : RoutedNetR (OTOutput P.Output) (NetR P)), r.2)) := by
  rcases netStepC_cases scfg kn c q with ⟨c', hc, hcall, hs⟩ | ⟨hph, hcall, hs⟩ |
    ⟨c', h, hc, hph, hcall, hs⟩ | ⟨c', h, f4, σ, hc, hph, hσ, hcall, hs⟩ |
    ⟨c', lab, f6, σ, hc, hph, hσ, hcall, hs⟩
  · refine Or.inl ⟨fun x hx => ?_, hcall⟩
    obtain ⟨a, r, hr, he⟩ := shape_support _ _ _ x
      ((netAct_eq scfg kn q c _ _ hcall fun a => rfl) ▸ hx)
    obtain ⟨y, hy⟩ := hs a
    rw [hy] at hr
    rw [he, mem_support_pure' hr]
    exact Or.inl hc
  · refine Or.inl ⟨fun x hx => ?_, hcall⟩
    obtain ⟨a, r, hr, he⟩ := shape_support _ _ _ x
      ((netAct_eq scfg kn q c _ _ hcall fun a => rfl) ▸ hx)
    rw [hs a] at hr
    rw [he, mem_support_pure' hr]
    exact Or.inr (Or.inl ⟨hph, rfl⟩)
  · exact Or.inr (Or.inl ⟨c', h, hc, hph, hcall, netAct_eq scfg kn q c _ _ hcall hs⟩)
  · exact Or.inr (Or.inr ⟨c', h, f4, σ, hc, hph, hσ, hcall, netAct_eq scfg kn q c _ _ hcall hs⟩)
  · refine Or.inl ⟨fun x hx => ?_, hcall⟩
    obtain ⟨a, r, hr, he⟩ := shape_support _ _ _ x
      ((netAct_eq scfg kn q c _ _ hcall fun a => rfl) ▸ hx)
    rw [hs a] at hr
    rw [he, mem_support_pure' hr]
    rcases flight6Core_snd c' lab σ f6 with h6 | ⟨o, h6⟩
    · rw [h6]
      exact Or.inl hc
    · rw [h6]
      exact Or.inr (Or.inr ⟨c', lab, o, hc, hph, rfl⟩)

/-! ### Every activation -/

/-- The packet-hash call of an activation (`idle` off the network port). -/
def hashCall : RIdx P → Core P → HCall P
  | .inr (.inr (.deliver i)), c => netCall c (.deliver i)
  | .inr (.inr (.read i)), c => netCall c (.read i)
  | .inr (.inr (.inject i m)), c => netCall c (.inject i m)
  | _, _ => .idle

/-- **Every activation of the core handler, by cases**: quiet with no hash call but a forwarded
`query`, flight 3, or the decision. The reply of the last two is `w r.1` for the network reply
`r.1`. -/
theorem coreHandle_cases (q : RIdx P) (c : Core P) :
    ((∀ x ∈ OracleComp.support ((coreHandle scfg kn q).run c), Quiet c x.2) ∧
      hashCall q c = .idle) ∨
    (∃ w : NetR P → RSpec P q, ∃ c₀ h, Calm c c₀ ∧ c.phase = .wait2 ∧ hashCall q c = .extract h ∧
      (coreHandle scfg kn q).run c = callH (.extract h) >>= fun a =>
        ProbOracleComp.sample (front3 c₀ h a.1) >>= fun r => pure (w r.1, r.2)) ∨
    (∃ w : NetR P → RSpec P q, ∃ c₀ h f4 σ, Calm c c₀ ∧ c.phase = .wait4 h ∧ c.σ = some σ ∧
      hashCall q c = .read f4.1 ∧
      (coreHandle scfg kn q).run c = callH (.read f4.1) >>= fun a =>
        ProbOracleComp.sample (decision scfg kn c₀ h f4 σ a.2) >>= fun r => pure (w r.1, r.2)) := by
  -- The network ports.
  have net : ∀ nq : NetQ P, (∀ c, (coreHandle scfg kn (.inr (.inr nq))).run c = netAct scfg kn nq c)
      →
      (∀ c, hashCall (.inr (.inr nq)) c = netCall c nq) →
      ((∀ x ∈ OracleComp.support ((coreHandle scfg kn (.inr (.inr nq))).run c), Quiet c x.2) ∧
        hashCall (.inr (.inr nq)) c = .idle) ∨
      (∃ w : NetR P → RSpec P (.inr (.inr nq)), ∃ c₀ h, Calm c c₀ ∧ c.phase = .wait2 ∧
        hashCall (.inr (.inr nq)) c = .extract h ∧
        (coreHandle scfg kn (.inr (.inr nq))).run c = callH (.extract h) >>= fun a =>
          ProbOracleComp.sample (front3 c₀ h a.1) >>= fun r => pure (w r.1, r.2)) ∨
      (∃ w : NetR P → RSpec P (.inr (.inr nq)), ∃ c₀ h f4 σ, Calm c c₀ ∧ c.phase = .wait4 h ∧
        c.σ = some σ ∧ hashCall (.inr (.inr nq)) c = .read f4.1 ∧
        (coreHandle scfg kn (.inr (.inr nq))).run c = callH (.read f4.1) >>= fun a =>
          ProbOracleComp.sample (decision scfg kn c₀ h f4 σ a.2) >>= fun r =>
            pure (w r.1, r.2)) := by
    intro nq hrun hcallq
    rw [hrun, hcallq]
    rcases netAct_cases scfg kn nq c (V := Empty ⊕ RLend P (.inr (.inr nq))) with h | h | h
    · exact Or.inl h
    · obtain ⟨c₀, hh, hc, hph, hcall, he⟩ := h
      exact Or.inr (Or.inl ⟨Sum.inr, c₀, hh, hc, hph, hcall, he⟩)
    · obtain ⟨c₀, hh, f4, σ, hc, hph, hσ, hcall, he⟩ := h
      exact Or.inr (Or.inr ⟨Sum.inr, c₀, hh, f4, σ, hc, hph, hσ, hcall, he⟩)
  rcases q with ⟨i, x⟩ | ⟨i, x⟩ | nq
  · refine Or.inl ⟨fun y hy => ?_, rfl⟩
    rw [mem_support_pure' hy]
    by_cases hi : i = 0
    · simp only [hi, ite_true]
      exact Or.inl (Calm.refl c)
    · simp only [hi, ite_false]
      exact Or.inl (inputCore_calm x c)
  · refine Or.inl ⟨fun y hy => ?_, rfl⟩
    rw [mem_support_pure' hy]
    exact Or.inl (Calm.refl c)
  · rcases nq with i | i | ⟨i, m⟩ | cq
    · exact net (.deliver i) (fun _ => rfl) (fun _ => rfl)
    · exact net (.read i) (fun _ => rfl) (fun _ => rfl)
    · exact net (.inject i m) (fun _ => rfl) (fun _ => rfl)
    · refine Or.inl ⟨fun y hy => ?_, rfl⟩
      cases cq <;>
      · obtain ⟨a, ha⟩ := mem_support_bind' hy
        rw [mem_support_pure' ha]
        exact Or.inl (Calm.refl c)

/-- **One step of the core**: quiet, flight 3 (`front3Post`), or the decision (`decCore` with a
phase past the decision). -/
def Step (c c' : Core P) : Prop :=
  Quiet c c' ∨
    (∃ c₀ h e v, Calm c c₀ ∧ c.phase = .wait2 ∧ c' = front3Post c₀ h e v) ∨
    (∃ c₀ h f4 y b ab ph o fi, Calm c c₀ ∧ c.phase = .wait4 h ∧
      c' = { decCore c₀ h f4 y b ab with phase := ph, out := o, fin := fi } ∧ isPre ph = false)

omit [Nonempty P.OutSeed] in
/-- The possible results of flight 3, as an activation. -/
theorem front3_shape_support {V ρ : Type} (c₀ : Core P) (h : P.Flight2) (w : NetR P → ρ)
    (x : ρ × Core P)
    (hx : x ∈ OracleComp.support (callH (V := V) (.extract h) >>= fun a =>
      ProbOracleComp.sample (front3 c₀ h a.1) >>= fun r => pure (w r.1, r.2))) :
    ∃ e v, x.2 = front3Post c₀ h e v := by
  obtain ⟨a, r, hr, he⟩ := shape_support _ _ w x hx
  obtain ⟨v, rfl⟩ := front3_support c₀ h a.1 r hr
  exact ⟨a.1, v, he⟩

omit [Nonempty P.Table] in
/-- The possible results of the decision, as an activation. -/
theorem decision_shape_support {V ρ : Type} (c₀ : Core P) (h : P.Flight2) (f4 : P.Flight4)
    (σ : P.Choice) (w : NetR P → ρ) (x : ρ × Core P)
    (hx : x ∈ OracleComp.support (callH (V := V) (.read f4.1) >>= fun a =>
      ProbOracleComp.sample (decision scfg kn c₀ h f4 σ a.2) >>= fun r => pure (w r.1, r.2))) :
    ∃ y b ab ph o fi, x.2 = { decCore c₀ h f4 y b ab with phase := ph, out := o, fin := fi } ∧
      isPre ph = false := by
  obtain ⟨a, r, hr, he⟩ := shape_support _ _ w x hx
  obtain ⟨b, ab, ph, o, fi, hr', hp⟩ := decision_support scfg kn c₀ h f4 σ a.2 r hr
  exact ⟨a.2, b, ab, ph, o, fi, he.trans hr', hp⟩

/-- **Every possible result of an activation is a `Step` of the core.** -/
theorem coreHandle_step (q : RIdx P) (c : Core P) :
    ∀ x ∈ OracleComp.support ((coreHandle scfg kn q).run c), Step c x.2 := by
  intro x hx
  rcases coreHandle_cases scfg kn q c with ⟨hq, -⟩ | ⟨w, c₀, h, hc, hph, -, he⟩ |
    ⟨w, c₀, h, f4, σ, hc, hph, -, -, he⟩
  · exact Or.inl (hq x hx)
  · rw [he] at hx
    obtain ⟨e, v, hv⟩ := front3_shape_support c₀ h w x hx
    exact Or.inr (Or.inl ⟨c₀, h, e, v, hc, hph, hv⟩)
  · rw [he] at hx
    obtain ⟨y, b, ab, ph, o, fi, hv, hp⟩ := decision_shape_support scfg kn c₀ h f4 σ w x hx
    exact Or.inr (Or.inr ⟨c₀, h, f4, y, b, ab, ph, o, fi, hc, hph, hv, hp⟩)

end Cases

/-! ### Costs -/

/-- The packet-hash cost of a hash call, for the port costs `hc`. -/
def callCost (hc : HashQ P → ℕ) : HCall P → ℕ
  | .idle => 0
  | .extract t => hc (.extract t)
  | .read p => hc (.read p)

theorem callH_cost {V : Type} (hc : HashQ P → ℕ) (call : HCall P) :
    OracleComp.IsCostBounded (portCost (LE := HashLend P) (WZ := V) hc) (callH (V := V) call)
      (callCost hc call) := by
  cases call with
  | idle => exact .pure _ _
  | extract t =>
    exact (OracleComp.isCostBounded_map_iff _ _ _).mpr (OracleComp.IsCostBounded.query _)
  | read p =>
    exact (OracleComp.isCostBounded_map_iff _ _ _).mpr (OracleComp.IsCostBounded.query _)

/-- A private sample costs nothing on the port costs. -/
theorem sample_cost {V α : Type} (hc : HashQ P → ℕ) (p : ProbComp α) :
    OracleComp.IsCostBounded (portCost (LE := HashLend P) (WZ := V) hc)
      (ProbOracleComp.sample (spec := HashPorts P V) p) 0 :=
  (ProbOracleComp.isCostBounded_sample (spec := HashPorts P V)
    (fun q => portCost (LE := HashLend P) (WZ := V) hc (.inr q)) p).of_le fun q => by
      rcases q with k | q
      · exact le_rfl
      · exact le_rfl

/-- An activation of the shape of `netAct` costs its hash call. -/
theorem shape_cost {V ρ : Type} (hc : HashQ P → ℕ) (call : HCall P)
    (F : HAns P → ProbComp (NetR P × Core P)) (w : NetR P → ρ) :
    OracleComp.IsCostBounded (portCost (LE := HashLend P) (WZ := V) hc)
      (callH (V := V) call >>= fun a => ProbOracleComp.sample (F a) >>= fun r => pure (w r.1, r.2))
      (callCost hc call) := by
  have := (callH_cost (V := V) hc call).bind (m := 0) fun a =>
    (sample_cost (V := V) hc (F a)).bind (m := 0) fun r => .pure (w r.1, r.2) 0
  simpa using this

variable [Nonempty P.Table] [Nonempty P.OutSeed] (scfg : SimConfig P) (kn : Knobs)

/-- **The packet-hash cost of an activation**: `hc query` at a forwarded `query`, plus the cost of
the hash call of the network port. -/
theorem coreHandle_cost (hc : HashQ P → ℕ) (q : RIdx P) (c : Core P) :
    OracleComp.IsCostBounded (portCost (LE := HashLend P) (WZ := Empty ⊕ RLend P q) hc)
      ((coreHandle scfg kn q).run c) (hc .query * bindCost P q + callCost hc (hashCall q c)) := by
  rcases q with ⟨i, x⟩ | ⟨i, x⟩ | nq
  · exact .pure _ _
  · exact .pure _ _
  · -- The network ports: `netAct`, of the shape of `shape_cost`.
    have net : ∀ nq' : NetQ P, (∀ c, (coreHandle scfg kn (.inr (.inr nq'))).run c = netAct scfg kn
        nq' c) →
        hashCall (.inr (.inr nq')) c = netCall c nq' → bindCost P (.inr (.inr nq')) = 0 →
        OracleComp.IsCostBounded (portCost (LE := HashLend P)
            (WZ := Empty ⊕ RLend P (.inr (.inr nq'))) hc)
          ((coreHandle scfg kn (.inr (.inr nq'))).run c)
          (hc .query * bindCost P (.inr (.inr nq')) + callCost hc (hashCall (.inr (.inr nq')) c)) :=
              by
      intro nq' hrun hcall hb
      rw [hrun, netAct_eq scfg kn nq' c (netCall c nq') _ rfl fun _ => rfl, hcall, hb, Nat.mul_zero,
        Nat.zero_add]
      exact shape_cost hc _ _ _
    rcases nq with i | i | ⟨i, m⟩ | cq
    · exact net (.deliver i) (fun _ => rfl) rfl rfl
    · exact net (.read i) (fun _ => rfl) rfl rfl
    · exact net (.inject i m) (fun _ => rfl) rfl rfl
    · cases cq
      · simp only [coreHandle, StateT.run, bindCost, hashCall, callCost, Nat.mul_zero, Nat.add_zero]
        exact ((OracleComp.IsCostBounded.query _).bind fun _ => .pure _ 0).mono (by simp [portCost])
      · simp only [coreHandle, StateT.run, bindCost, hashCall, callCost, Nat.mul_one, Nat.add_zero,
          callQuery]
        exact ((OracleComp.IsCostBounded.query _).bind fun _ => .pure _ 0).mono (by simp [portCost])

end EchoOT.BatchOTq.Sender.Inv
