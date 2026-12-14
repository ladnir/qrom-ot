module

public import EchoOT.BatchOTq.Receiver.Bind.Family
public import EchoOT.BatchOTq.Receiver.Bind.Uniform

/-!
# Step 1, Shadow: `W₀` → the shadow world

The shadow world `Wsh` is `W₀`, except that before flight 4 the adversary's packet-hash gate is
`(saltSlice η).piecewise V Hb`, with `V` an independent uniform table; the honest digest is still
read from `Hb`, and from flight 4 on the gate is `Hb`. For every program `Y` on the routed interface
of `W₀` whose coherent packet-hash queries are at most `Qb` on every path,

  `|Pr[W₀.run Y ρ ∈ S] − Pr[Wsh.run Y ρ ∈ S]| ≤ 2 Qb / √|Salt|`   (`step1`).

## Proof

* `W₀_eq_W0b`: `W₀` is the bind world `W0b` (`pre = none`, `dig = none`), exactly, by
  `run_eq_of_kernel` with the deterministic kernel `toW0`, which recomputes the packet from the
  recorded flight 1.
* `W0b` and `Wsh` are one machine `bindWorld P false _` with two inits (S2). Its activations are
  coupled along `R1` (`handlerCoupled1`), with nonce the salt `η`.
* **The change of variables at the init law** (`init0_eval`, `initSh_eval`; v1 note on step 1).
  For each salt `n`, swap `Hb` and `V` on the slice of `n` and relabel `V` by the permutation
  `σs n` of packets that exchanges the salts `η₀` and `n` (`shadow_change`). Both initial laws then
  draw `x = (T, H, V, c)` and a uniform nonce `n`, and start in

    side A (`W0b`): packet hash `Hbn H V n = (saltSlice n).piecewise (V ∘ σs n) H`, gate the same;
    side B (`Wsh`): packet hash `Hbn H V n`, gate `H`,

  with the sender's coins `c` with salt `n`. Side B's gate does not depend on `n`, and side A's
  gates `Hbn H V n` differ from it on the slice of `n` only, which are disjoint (`bindEnergy`).
* **The honest read is common to all nonces.** The packet of a sender with salt `n` is `(n, x)`,
  with `x` independent of `n` (`packet_withSalt`), and `Hbn H V n (n, x) = V (η₀, x)`. So the
  digest is the same for every `n` (`digestCommon1`), as `HandlerCoupled.Post` needs before the
  trigger. The relabelling `σs n` does not depend on flight 1: a packet's address is `(η, x)`, and
  `σs n` acts on the salt only. This is the old `HonestReadRefresh`
  (`lean/EchoOT/BatchOT/Receiver/Steps.lean`) with `addr n x = (n, x)`, whose collision pattern
  does not depend on `n`: here the pattern hypothesis is built into the address map.
* **The trigger** is the sender's flight 4, which reveals `η`: both sides set the gate to `Hb`, and
  the states are equal (the `done` case of `Post`).
-/

@[expose] public section

namespace EchoOT.BatchOTq.Receiver.Bind

open EchoOT.BatchOT EchoOT.BatchOTq Cslib Cslib.Quantum Cslib.Crypto.Protocols.UC
  Cslib.Crypto.Protocols.UC.Quantum Cslib.Probability

local notation "𝒰" => PMF.uniformOfFintype

variable {P : Params}

/-! ### `W₀` as a bind world -/

section Step0

/-- The phase of `W₀`'s sender that a phase of the bind worlds stands for: the packet is computed
from flight 1. -/
def BPhase.toS (T : P.Table) (c : SendCoins P) : BPhase P → SPhase P
  | .wait1 => .wait1
  | .wait3 f1 => .wait3 (Sender.packet T c f1)
  | .wait5 st => .wait5 st
  | .done => .done

/-- The state of `W₀` that a state of a bind world stands for. -/
def BState.toW0 (s : BState P) : W0State P :=
  ⟨⟨s.snd.coins, s.snd.msgs, s.snd.phase.toS s.T s.snd.coins, s.snd.out⟩, s.T, s.Hb, s.rOut⟩

/-- The states of `W0b`: no shadow gate and no digest coin. -/
def Inv0 (s : BState P) : Prop := s.pre = none ∧ s.dig = none

theorem toW0_send (s : BState P) (hs : Inv0 s) (m : Flight P) :
    s.toW0.send m = ((bSendOn false s m).1, (bSendOn false s m).2.toW0) ∧
      Inv0 (bSendOn false s m).2 := by
  obtain ⟨⟨c, msgs, ph, out⟩, T, Hb, pre, dig, rOut⟩ := s
  obtain ⟨rfl, rfl⟩ := hs
  cases ph with
  | wait1 =>
    cases m <;> exact ⟨rfl, rfl, rfl⟩
  | wait3 f1 =>
    cases m <;> exact ⟨rfl, rfl, rfl⟩
  | wait5 st =>
    cases m with
    | f5 f5 =>
      cases msgs with
      | none => exact ⟨rfl, rfl, rfl⟩
      | some msgs =>
        rcases h6 : Sender.flight6 T c msgs (some st) (some f5) with _ | f6
        · simp [W0State.send, senderOn, bSendOn, BState.toW0, BPhase.toS, h6, Inv0]
        · simp [W0State.send, senderOn, bSendOn, BState.toW0, BPhase.toS, h6, Inv0]
    | _ => exact ⟨rfl, rfl, rfl⟩
  | done => cases m <;> exact ⟨rfl, rfl, rfl⟩

theorem toW0_net (q : NetQ P) (s : BState P) (hs : Inv0 s) :
    w0NetC q s.toW0 = ((netC false q s).1, (netC false q s).2.toW0) ∧ Inv0 (netC false q s).2 := by
  rcases q with i | i | ⟨i, m⟩ | c
  · by_cases hi : i = 0
    · subst hi
      rcases hr : s.rOut with _ | m
      · simp [w0NetC, netC, hr, BState.toW0, hs]
      · have h := toW0_send s hs m
        simp only [w0NetC, netC, hr, BState.toW0] at h ⊢
        exact h
    · simp [w0NetC, netC, hi, hs]
  · by_cases hi : i = 0 <;> simp [w0NetC, netC, hi, BState.toW0, hs]
  · by_cases hi : i = 0
    · simp [w0NetC, netC, hi, hs]
    · have h := toW0_send { s with rOut := some m } hs m
      simp only [w0NetC, netC, hi, ite_false]
      exact h
  · exact ⟨rfl, hs⟩

theorem toW0_input (i : Fin 2) (x : BatchInput P) (s : BState P) :
    w0Input i x s.toW0 = ((bInput i x s).1, (bInput i x s).2.toW0) ∧
      ((bInput i x s).2.pre = s.pre ∧ (bInput i x s).2.dig = s.dig) := by
  obtain ⟨⟨c, msgs, ph, out⟩, T, Hb, pre, dig, rOut⟩ := s
  by_cases hi : i = 0
  · cases x <;> cases msgs <;> simp [w0Input, bInput, hi, senderInput, BState.toW0]
  · simp [w0Input, bInput, hi]

variable [Nonempty P.Table] [Nonempty {Δ : P.L // P.π Δ = 1}] [Nonempty P.Salt]
  [Nonempty P.Offset] [Nonempty P.OutSalt] (encS : ProbComp P.EncCoins)

variable {WZ : Type} [Wires WZ] {Ref : Type} [Fintype Ref] [DecidableEq Ref] {α : Type}

/-- A classical network call: `W₀`'s on `toW0 s` is `W0b`'s on `s`. -/
theorem kstep0_net (q : NetQ P) (hq : ∀ c, q ≠ .ro c) (s : BState P) (hs : Inv0 s) :
    KStep (W₀ P encS) (W0b P encS) (fun s => (PMF.pure ()).map fun _ => BState.toW0 s)
      (.inr (.inr q)) s := by
  refine kstep_sample (W₀ P encS) (W0b P encS) (PMF.pure ()) (fun s _ => BState.toW0 s)
    (.inr (.inr q)) s Sum.inr (fun s₁ => pure (w0NetC q s₁)) (pure (netC false q s))
    (fun _ => ?_) ?_ ?_
  · rcases q with i | i | ⟨i, m⟩ | c
    · rfl
    · rfl
    · rfl
    · exact absurd rfl (hq c)
  · exact (bindWorld_handle_net (init0 P encS) false q hq s).trans rfl
  · change (PMF.pure ()).bind (fun _ => PMF.pure (w0NetC q s.toW0)) =
      (PMF.pure (netC false q s)).bind fun x => (PMF.pure ()).map fun _ => (x.1, x.2.toW0)
    rw [PMF.pure_bind, PMF.pure_bind, PMF.pure_map, (toW0_net q s hs).1]

/-- A coherent packet-hash query: `W0b`'s gate is `Hb`, as in `W₀`. -/
theorem kstep0_bind (s : BState P) (hs : Inv0 s) :
    KStep (W₀ P encS) (W0b P encS) (fun s => (PMF.pure ()).map fun _ => BState.toW0 s)
      (.inr (.inr (.ro .bindQuery))) s := by
  have hg : s.gate = s.Hb := by simp [BState.gate, hs.1]
  intro τ oracle t
  exact kstep_query (W₀ P encS) (W0b P encS) (PMF.pure ()) (fun s _ => s.toW0)
    (.inr (.inr (.ro .bindQuery))) s (bindGateOp P s.gate Function.Embedding.inr)
    (Sum.inr none) (fun _ => by rw [hg]; rfl) rfl oracle t

/-- A classical network call of `W0b` keeps `Inv0`. -/
theorem keep0_net (q : NetQ P) (hq : ∀ c, q ≠ .ro c) (s : BState P) (hs : Inv0 s) :
    KKeep (W0b P encS) Inv0 (.inr (.inr q)) s :=
  keep_pure (W0b P encS) Inv0 (.inr (.inr q)) s (Sum.inr (netC false q s).1) (netC false q s).2
    (bindWorld_handle_net (init0 P encS) false q hq s) (toW0_net q s hs).2

/-- A party input of `W0b` keeps `Inv0`. -/
theorem keep0_inl (i : Fin 2) (x : BatchInput P) (s : BState P) (hs : Inv0 s) :
    KKeep (W0b P encS) Inv0 (.inl (i, x)) s :=
  have h := (toW0_input i x s).2
  keep_pure (W0b P encS) Inv0 (.inl (i, x)) s (bInput i x s).1 (bInput i x s).2 rfl
    ⟨h.1.trans hs.1, h.2.trans hs.2⟩

/-- The initial states of `W0b` satisfy `Inv0`. -/
theorem init0_Inv : ∀ s ∈ (init0 P encS).eval.support, Inv0 s := by
  intro s hs
  simp only [init0, ProbComp.eval_bind, ProbComp.eval_uniform, ProbComp.eval_pure,
    PMF.mem_support_bind_iff, PMF.mem_support_pure_iff] at hs
  obtain ⟨_, -, _, -, _, -, rfl⟩ := hs
  exact ⟨rfl, rfl⟩

variable (P) in
/-- **`W₀` is the bind world `W0b`**, for every program on the routed interface. -/
theorem W₀_eq_W0b (Y : ProbOracleComp (QPorts WZ (RLend P) (RSpec P)) α)
    (ρ : DeviceState (Wires.card WZ) Ref Unit) :
    (W₀ P encS).run Y ρ = (W0b P encS).run Y ρ := by
  refine QMachine.run_eq_of_kernel (W₀ P encS) (W0b P encS) Inv0
    (fun s => (PMF.pure ()).map fun _ => BState.toW0 s) (fun q s hs => ?step)
    (fun q s hs => ?keep) ?init ?initInv Y ρ
  case step =>
    have h : KStep (W₀ P encS) (W0b P encS)
        (fun s => (PMF.pure ()).map fun _ => BState.toW0 s) q s := by
      rcases q with ⟨i, x⟩ | y | q
      · refine kstep_sample (W₀ P encS) (W0b P encS) (PMF.pure ()) (fun s _ => s.toW0) _ s id
          (fun s₁ => pure (w0Input i x s₁)) (pure (bInput i x s)) (fun _ => rfl) rfl ?_
        change (PMF.pure ()).bind (fun _ => PMF.pure (w0Input i x s.toW0)) =
          (PMF.pure (bInput i x s)).bind fun x => (PMF.pure ()).map fun _ => (x.1, x.2.toW0)
        rw [PMF.pure_bind, PMF.pure_bind, PMF.pure_map, (toW0_input i x s).1]
      · refine kstep_sample (W₀ P encS) (W0b P encS) (PMF.pure ()) (fun s _ => s.toW0) _ s id
          (fun s₁ => pure (Sum.inl none, s₁)) (pure (Sum.inl none, s)) (fun _ => rfl) rfl ?_
        change (PMF.pure ()).bind (fun _ => PMF.pure (Sum.inl none, s.toW0)) =
          (PMF.pure (Sum.inl none, s)).bind fun x => (PMF.pure ()).map fun _ => (x.1, x.2.toW0)
        rw [PMF.pure_bind, PMF.pure_bind, PMF.pure_map]
      · rcases q with i | i | ⟨i, m⟩ | c
        · exact kstep0_net encS (.deliver i) (fun _ h => nomatch h) s hs
        · exact kstep0_net encS (.read i) (fun _ h => nomatch h) s hs
        · exact kstep0_net encS (.inject i m) (fun _ h => nomatch h) s hs
        · rcases c with _ | _
          · exact kstep_query (W₀ P encS) (W0b P encS) (PMF.pure ()) (fun s _ => s.toW0)
              (.inr (.inr (.ro .mainQuery))) s (mainGateOp P s.T Function.Embedding.inr)
              (Sum.inr none) (fun _ => rfl) rfl
          · exact kstep0_bind encS s hs
    intro τ oracle t
    exact h oracle t
  case keep =>
    change KKeep (W0b P encS) Inv0 q s
    rcases q with ⟨i, x⟩ | y | q
    · exact keep0_inl encS i x s hs
    · exact keep_pure (W0b P encS) Inv0 (.inr (.inl y)) s (Sum.inl none) s rfl hs
    · rcases q with i | i | ⟨i, m⟩ | c
      · exact keep0_net encS (.deliver i) (fun _ h => nomatch h) s hs
      · exact keep0_net encS (.read i) (fun _ h => nomatch h) s hs
      · exact keep0_net encS (.inject i m) (fun _ h => nomatch h) s hs
      · rcases c with _ | _
        · exact keep_query _ Inv0 _ s (mainGateOp P s.T Function.Embedding.inr) (Sum.inr none)
            rfl hs
        · exact keep_query _ Inv0 _ s (bindGateOp P s.gate Function.Embedding.inr) (Sum.inr none)
            rfl hs
  case init =>
    simp only [W₀, W0b, bindWorld, flatWorld, init0, ProbComp.eval_bind, ProbComp.eval_uniform,
      ProbComp.eval_pure, PMF.bind_bind, PMF.pure_bind, PMF.pure_map]
    rfl
  case initInv =>
    exact init0_Inv encS

end Step0

/-! ### Step 1 -/

section Step1

variable [Nonempty P.Salt]

variable (P) in
/-- The salt to which the relabelling `σs n` moves the slice of `n`. -/
noncomputable def η₀ : P.Salt := Classical.arbitrary _

/-- The relabelling of packets that exchanges the salts `η₀` and `n`. It acts on the salt only, so
it does not depend on flight 1. -/
noncomputable def σs (n : P.Salt) : P.Packet ≃ P.Packet :=
  Equiv.prodCongr (Equiv.swap (η₀ P) n) (Equiv.refl _)

/-- The packet hash at nonce `n` after the change of variables: `V` relabelled on the slice of
`n`, `H` elsewhere. -/
noncomputable def Hbn (H V : P.BindTable) (n : P.Salt) : P.BindTable :=
  (saltSlice P n).piecewise (V ∘ σs n) H

theorem Hbn_of_not_mem (H V : P.BindTable) (n : P.Salt) (L : P.Packet)
    (hL : L ∉ saltSlice P n) : Hbn H V n L = H L :=
  Finset.piecewise_eq_of_notMem _ _ _ hL

/-- **The honest digest is common to all nonces**: `Hbn H V n (n, x) = V (η₀, x)`. -/
theorem digestCommon1 (H V : P.BindTable) : DigestCommon (Hbn H V) none := by
  refine Or.inr ⟨fun x => V (η₀ P, x), fun n x => ?_⟩
  have hmem : ((n, x) : P.Packet) ∈ saltSlice P n := mem_saltSlice.mpr rfl
  rw [Hbn, Finset.piecewise_eq_of_mem _ _ _ hmem]
  simp [σs]

/-- **The untriggered relation of step 1**: side A is `W0b`'s family (packet hash `Hbn H V n`, no
shadow), side B the shadow world's (packet hash `Hbn H V n`, gate `H`). -/
def R1 (a b : P.Salt → BState P) : Prop :=
  ∃ s₀ T H V rOut, a = famState s₀ T (Hbn H V) (fun _ => none) none rOut ∧
    b = famState s₀ T (Hbn H V) (fun _ => some H) none rOut

/-- **The activations are coupled** along `R1`, with constant `2` and cost `1` per coherent
packet-hash query, for every initial law. -/
theorem handlerCoupled1 (init : ProbComp (BState P)) :
    (bindWorld P false init).HandlerCoupled 2 R1 (bindCost P) := by
  rintro q a b ⟨s₀, T, H, V, rOut, rfl, rfl⟩
  have hR : ∀ s₀' rOut', R1 (famState s₀' T (Hbn H V) (fun _ => none) none rOut')
      (famState s₀' T (Hbn H V) (fun _ => some H) none rOut') :=
    fun s₀' rOut' => ⟨s₀', T, H, V, rOut', rfl, rfl⟩
  rcases q with ⟨i, x⟩ | y | q
  · exact .ret _ _ (post_input s₀ T _ _ _ none rOut (fun s₀' => hR s₀' rOut) i x)
  · refine .ret _ _ ?_
    exact Or.inl ⟨⟨Sum.inl none, fun _ => ⟨rfl, rfl⟩⟩, hR s₀ rOut⟩
  · have hnet : ∀ q : NetQ P, (∀ c, q ≠ .ro c) → GatesCoupled 2 (HandlerCoupled.Post R1)
        (bindCost P (.inr (.inr q)))
        (fun n => ((bindWorld P false init).handle (.inr (.inr q))).run
          (famState s₀ T (Hbn H V) (fun _ => none) none rOut n))
        (fun n => ((bindWorld P false init).handle (.inr (.inr q))).run
          (famState s₀ T (Hbn H V) (fun _ => some H) none rOut n)) := fun q hq =>
      coupled_net init false q hq _ _
        (post_net false s₀ T _ _ _ none rOut (digestCommon1 H V) hR q)
    rcases q with i | i | ⟨i, m⟩ | c
    · exact hnet _ (fun _ h => nomatch h)
    · exact hnet _ (fun _ h => nomatch h)
    · exact hnet _ (fun _ h => nomatch h)
    · rcases c with _ | _
      · exact .same Function.Embedding.inr (xorGate (mainFun P T))
          (fun n _ => pure ((Sum.inr none : RoutedNetR (OTOutput P.Output) (NetR P)), famState s₀ T
              (Hbn H V) (fun _ => none) none rOut n))
          (fun n _ => pure ((Sum.inr none : RoutedNetR (OTOutput P.Output) (NetR P)), famState s₀ T
              (Hbn H V) (fun _ => some H) none rOut n))
          (.ret _ _ (Or.inl ⟨⟨Sum.inr none, fun _ => ⟨rfl, rfl⟩⟩, hR s₀ rOut⟩))
      · exact .query (q := 0) Function.Embedding.inr
          (fun n => xorGate (bindFun P (Hbn H V n))) (xorGate (bindFun P H))
          (fun n _ => pure ((Sum.inr none : RoutedNetR (OTOutput P.Output) (NetR P)), famState s₀ T
              (Hbn H V) (fun _ => none) none rOut n))
          (fun n _ => pure ((Sum.inr none : RoutedNetR (OTOutput P.Output) (NetR P)), famState s₀ T
              (Hbn H V) (fun _ => some H) none rOut n))
          (bindEnergy H (Hbn H V) (Hbn_of_not_mem H V))
          (.ret _ _ (Or.inl ⟨⟨Sum.inr none, fun _ => ⟨rfl, rfl⟩⟩, hR s₀ rOut⟩))

/-! ### The initial laws -/

variable [Nonempty P.Table] [Nonempty {Δ : P.L // P.π Δ = 1}] [Nonempty P.Offset]
  [Nonempty P.OutSalt] (encS : ProbComp P.EncCoins)

variable (P) in
/-- The law of `x = (T, H, V, c)`: uniform tables and the sender's coins. -/
noncomputable def μ₁ : PMF (P.Table × P.BindTable × P.BindTable × SendCoins P) :=
  (𝒰 P.Table).bind fun T => (𝒰 P.BindTable).bind fun H => (𝒰 P.BindTable).bind fun V =>
    (sendCoinsS P encS).eval.map fun c => (T, H, V, c)

/-- Side A of step 1 at `x` and nonce `n`. -/
noncomputable def sA1 (x : P.Table × P.BindTable × P.BindTable × SendCoins P) (n : P.Salt) : BState
    P :=
  famState (BSnd.init x.2.2.2) x.1 (Hbn x.2.1 x.2.2.1) (fun _ => none) none none n

/-- Side B of step 1 at `x` and nonce `n`. -/
noncomputable def sB1 (x : P.Table × P.BindTable × P.BindTable × SendCoins P) (n : P.Salt) : BState
    P :=
  famState (BSnd.init x.2.2.2) x.1 (Hbn x.2.1 x.2.2.1) (fun _ => some x.2.1) none none n

/-- The mixture over `x ∼ μ₁` and the nonce, with the coins and the nonce drawn first. -/
theorem μ₁_bind (s : P.Table × P.BindTable × P.BindTable × SendCoins P → P.Salt → BState P) :
    (μ₁ P encS).bind (fun x => (𝒰 P.Salt).map (s x)) =
      (𝒰 P.Table).bind fun T => (sendCoinsS P encS).eval.bind fun c => (𝒰 P.Salt).bind fun n =>
        (𝒰 P.BindTable).bind fun H => (𝒰 P.BindTable).bind fun V =>
          PMF.pure (s (T, H, V, c) n) := by
  simp only [μ₁, PMF.map, Function.comp_def, PMF.bind_bind, PMF.pure_bind]
  refine congrArg _ (funext fun T => ?_)
  refine (congrArg _ (funext fun H => bind_comm_two _ _ _ _)).trans ?_
  exact bind_comm_two _ _ _ _

variable (P) in
/-- **`W0b`'s initial law, after the change of variables.** -/
theorem init0_eval :
    (init0 P encS).eval = (μ₁ P encS).bind fun x => (𝒰 P.Salt).map (sA1 x) := by
  rw [μ₁_bind]
  simp only [init0, ProbComp.eval_bind, ProbComp.eval_uniform, ProbComp.eval_pure]
  refine congrArg _ (funext fun T => ?_)
  refine (congrArg _ (funext fun Hb => sendCoinsS_resalt encS _)).trans ?_
  rw [bind_comm_two (𝒰 P.BindTable) (sendCoinsS P encS).eval (𝒰 P.Salt)]
  refine congrArg _ (funext fun c => congrArg _ (funext fun n => ?_))
  exact shadow_change_fst (saltSlice P n) (σs n)
    (fun Hb => PMF.pure (⟨BSnd.init { c with η := n }, T, Hb, none, none, none⟩ : BState P))

variable (P) in
/-- **The shadow world's initial law, after the change of variables.** -/
theorem initSh_eval :
    (initSh P encS).eval = (μ₁ P encS).bind fun x => (𝒰 P.Salt).map (sB1 x) := by
  rw [μ₁_bind]
  simp only [initSh, ProbComp.eval_bind, ProbComp.eval_uniform, ProbComp.eval_pure]
  refine congrArg _ (funext fun T => ?_)
  refine (congrArg _ (funext fun Hb => congrArg _ (funext fun V =>
    sendCoinsS_resalt encS _))).trans ?_
  refine (congrArg _ (funext fun Hb => bind_comm_two (𝒰 P.BindTable) (sendCoinsS P encS).eval
    (𝒰 P.Salt) _)).trans ?_
  rw [bind_comm_two (𝒰 P.BindTable) (sendCoinsS P encS).eval (𝒰 P.Salt)]
  refine congrArg _ (funext fun c => congrArg _ (funext fun n => ?_))
  exact shadow_change (saltSlice P n) (σs n)
    (fun Hb G => PMF.pure (⟨BSnd.init { c with η := n }, T, Hb, some G, none, none⟩ :
      BState P))

/-! ### The step -/

variable {WZ : Type} [Wires WZ] {Ref : Type} [Fintype Ref] [DecidableEq Ref] {α : Type}

variable (P) in
/-- **Step 1 on the bind worlds**: `W0b` and the shadow world. -/
theorem step1_flat (Y : ProbOracleComp (QPorts WZ (RLend P) (RSpec P)) α) {Qb : ℕ}
    (hQ : OracleComp.IsCostBounded (portCost (bindCost P)) Y Qb)
    (ρ : DeviceState (Wires.card WZ) Ref Unit) (S : Set α) :
    |(((W0b P encS).run Y ρ).toOuterMeasure S).toReal -
      (((Wsh P encS).run Y ρ).toOuterMeasure S).toReal| ≤
      2 * Qb / √(Fintype.card P.Salt) := by
  rw [mul_comm]
  exact QMachine.abs_sub_run_withInit_le (M := bindWorld P false (init0 P encS))
    (handlerCoupled1 _) (by norm_num) Y hQ (μ₁ P encS) sA1 sB1
    (fun x => ⟨_, _, _, _, _, rfl, rfl⟩) (init0 P encS) (initSh P encS) (init0_eval P encS)
    (initSh_eval P encS) ρ S

variable (P) in
/-- **Step 1, Shadow**: `W₀` and the shadow world give every program on the routed interface,
from every state of its wires, probabilities within `2 Qb / √|Salt|` on every event, where `Qb`
bounds its coherent packet-hash queries. -/
theorem step1 (Y : ProbOracleComp (QPorts WZ (RLend P) (RSpec P)) α) {Qb : ℕ}
    (hQ : OracleComp.IsCostBounded (portCost (bindCost P)) Y Qb)
    (ρ : DeviceState (Wires.card WZ) Ref Unit) (S : Set α) :
    |(((W₀ P encS).run Y ρ).toOuterMeasure S).toReal -
      (((Wsh P encS).run Y ρ).toOuterMeasure S).toReal| ≤
      2 * Qb / √(Fintype.card P.Salt) := by
  rw [W₀_eq_W0b P encS Y ρ]
  exact step1_flat P encS Y hQ ρ S

end Step1

end EchoOT.BatchOTq.Receiver.Bind
