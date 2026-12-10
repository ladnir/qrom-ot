module

public import EchoOT.BatchOTq.Receiver.SaltFlat
public import EchoOT.BatchOTq.Receiver.HiddenSpike

/-!
# The hidden family of senders: the rows-end core and the hidden core (steps 5–7)

Steps 5, 6 and 7 of the corrupt-receiver chain run over flat worlds built by `SaltFlat.flatMachine`
from a classical core. This file defines one family of cores, the **hidden family**, and its two
members:

* `Cend`: the rows-end core. It is the tweak world's sender (`Bind.bSendOn true`) with flight 4's
  row ciphertexts produced by a **rows part** `R` (`RowsPart`), and with the tags and flight 6
  computed honestly with the difference `Δ`.
* `Chid`: the hidden core. Its opposite tags are an independent uniform `W` and its unselected
  final ciphertexts an independent uniform `oM`, both init coins; it does not hold `Δ` at all.

## The rows part

`RowsPart P` is the parameter for the part of the sender that step 4 changes:
`R.pkt T r η ξ f1 ρ : P.Packet` is flight 4's packet (salt, offsets and row ciphertexts), from the
main table `T`, the sender's base labels `r`, its packet salt `η`, a coin `ξ : R.Coin` drawn by
`R.coinS` at init, flight 1 and flight 3. Its type does not let it see `Δ`, the out-salt `ζ`, `W`,
`oM` or the spare table `U`. `R.Admissible`: it reads `T` only off the bit-tag domain and the
output-hash domain.

The labels `r` that the core holds are the **base labels**: the tags and flight 6 are computed from
`r` and `Δ` by the honest formulas, which depend on each `rᵢ` only up to adding a multiple of `Δ`
(`lam` is invariant under `x ↦ x + Δ`). The rows world's sender, with labels `r̃ + (h + 1) Δ`, gives
the same tags and flight 6.

## The state `HState P R X`

The base labels `r`, the salt `η`, the rows coin `ξ`, the out-salt `ζ`, a family-specific coin `x`
(`Δ` for `Cend`, `(W, oM)` for `Chid`), the input `msgs`, the phase, the last outgoing flight `out`,
the packet hash `Hb`, the digest coin `h` and the corrupted receiver's last flight `rOut`. As in the
tweak world, flight 1 is answered with the digest coin `h`, and flight 4 programs `Hb` at the packet
to `h`. The phase `done f5 msgs` records the flight 5 and the input that flight 6 was computed from.

## Main results

* `hStep_relab`, `hStep_phase`, `hStep_keep`, `hStep_proc`: the activations of two members of the
  family, on states that differ only in the coin `x` and the out-salt, correspond as soon as the
  values they compute (packet, tags, flight 6) agree.
* `hCore_gated`: every member whose tags read the table off the output domain is gated, for an
  admissible rows part. `Cend_gated`, `Chid_gated`.
* `kInit`, `kInit_eval`: the initial law of the core, with the out-salt drawn last and uniformly.
-/

@[expose] public section

namespace EchoOT.BatchOTq.Receiver.Hidden

open EchoOT.BatchOT EchoOT.BatchOTq Cslib Cslib.Quantum Cslib.Crypto.Protocols.UC
  Cslib.Crypto.Protocols.UC.Quantum Cslib.Probability
open EchoOT.BatchOTq.Receiver.SaltFlat (RQ Core)
open EchoOT.BatchOTq.Receiver.HiddenSpike (OddL WTab xj yj tagsD tagsO hiddenF6)

variable {P : Params}

/-! ### The rows part -/

variable (P) in
/-- **The rows part**: flight 4's packet, from the main table, the base labels, the packet salt, a
coin of its own, flight 1 and flight 3. -/
structure RowsPart : Type 1 where
  /-- The rows part's own coin, drawn at init. -/
  Coin : Type
  /-- The law of the coin. -/
  coinS : ProbComp Coin
  /-- Flight 4's packet. -/
  pkt : P.Table → (P.Row → P.L) → P.Salt → Coin → P.Flight1 → P.Seed → P.Packet

/-- **An admissible rows part** reads the main table only off the bit-tag domain and the
output-hash domain. -/
def RowsPart.Admissible (R : RowsPart P) : Prop :=
  ∀ T T' : P.Table, (∀ a : P.Addr, a.1 ≠ .bit → a.1 ≠ .out → T' a = T a) →
    ∀ r η ξ f1 ρ, R.pkt T' r η ξ f1 ρ = R.pkt T r η ξ f1 ρ

/-! ### The state -/

variable (P) in
/-- The sender's phase in the hidden family: the flight it expects next. -/
inductive HPhase : Type
  /-- Expects flight 1. -/
  | wait1
  /-- Received flight 1 `f1`; expects flight 3. -/
  | wait3 (f1 : P.Flight1)
  /-- Sent flight 4; expects flight 5. -/
  | wait5
  /-- Sent flight 6, computed from the flight 5 `f5` and the input `msgs`. -/
  | done (f5 : P.Flight5) (msgs : P.Pairs)

/-- Whether the sender has sent flight 6. -/
def HPhase.isDone : HPhase P → Bool
  | .done _ _ => true
  | _ => false

variable (P) in
/-- The core state of the hidden family (see the module docstring). -/
structure HState (R : RowsPart P) (X : Type) : Type where
  /-- The sender's base labels. -/
  r : P.Row → P.L
  /-- The packet salt. -/
  η : P.Salt
  /-- The rows part's coin. -/
  ξ : R.Coin
  /-- The out-salt. -/
  ζ : P.OutSalt
  /-- The family-specific coin: `Δ` (rows-end), `(W, oM)` (hidden). -/
  x : X
  /-- The sender's input, write-once. -/
  msgs : Option P.Pairs
  /-- The flight the sender expects next. -/
  phase : HPhase P
  /-- The sender's last outgoing flight. -/
  out : Option (Flight P)
  /-- The packet hash. -/
  Hb : P.BindTable
  /-- The digest coin. -/
  h : BitVec P.wb
  /-- The corrupted receiver's last injected flight. -/
  rOut : Option (Flight P)

variable {R : RowsPart P} {X Y Z : Type}

/-- The state with its coin `x` and its out-salt replaced. -/
def HState.relab (k : HState P R X) (y : Y) (ζ' : P.OutSalt) : HState P R Y :=
  ⟨k.r, k.η, k.ξ, ζ', y, k.msgs, k.phase, k.out, k.Hb, k.h, k.rOut⟩

@[simp] theorem HState.relab_self (k : HState P R X) : k.relab k.x k.ζ = k := rfl

@[simp] theorem HState.relab_relab (k : HState P R X) (y : Y) (z : Z) (ζ₁ ζ₂ : P.OutSalt) :
    (k.relab y ζ₁).relab z ζ₂ = k.relab z ζ₂ := rfl

theorem HState.relab_of_eq (k : HState P R X) {y : X} {ζ' : P.OutSalt} (hx : k.x = y)
    (hζ : k.ζ = ζ') : k.relab y ζ' = k := by
  subst hx hζ; rfl

/-! ### The senders -/

variable (P) in
/-- What distinguishes the members of the family: the tags and flight 6, from the coin `x`. -/
structure SendF (X : Type) : Type where
  /-- Flight 4's tags, from the coin, the base labels, the salt, the table and the seed. -/
  tags : X → (P.Row → P.L) → P.Salt → P.Table → P.Seed → P.Check → ZMod 2 → ZMod 2
  /-- Flight 6's ordered pairs, from the coin, the base labels, the out-salt, the table, the input
  and flight 5. -/
  f6 : X → (P.Row → P.L) → P.OutSalt → P.Table → P.Pairs → P.Flight5 → Fin P.n → ZMod 2 → P.M

/-- **The sender of the hidden family** processes the flight `m` with the main table `T`.
Flight 1: reply the digest coin. Flight 3: send flight 4, the rows part's packet with the tags, and
program `Hb` at the packet to the digest. Flight 5 (with the input present): send flight 6.
Anything else is ignored. -/
def hSend (F : SendF P X) (T : P.Table) (s : HState P R X) (m : Flight P) :
    NetR P × HState P R X :=
  match s.phase, m with
  | .wait1, .f1 f1 => (some (.f2 s.h), { s with phase := .wait3 f1, out := some (.f2 s.h) })
  | .wait3 f1, .f3 ρ =>
    (some (.f4 (R.pkt T s.r s.η s.ξ f1 ρ, F.tags s.x s.r s.η T ρ)),
      { s with phase := .wait5,
               out := some (.f4 (R.pkt T s.r s.η s.ξ f1 ρ, F.tags s.x s.r s.η T ρ)),
               Hb := Function.update s.Hb (R.pkt T s.r s.η s.ξ f1 ρ) s.h })
  | .wait5, .f5 f5 =>
    match s.msgs with
    | some msgs =>
      (some (.f6 (s.ζ, F.f6 s.x s.r s.ζ T msgs f5)),
        { s with phase := .done f5 msgs, out := some (.f6 (s.ζ, F.f6 s.x s.r s.ζ T msgs f5)) })
    | none => (none, s)
  | _, _ => (none, s)

/-- A party input: the sender's input for party `0` (`send msgs`, write-once); refused for party
`1`. -/
def hInput (i : Fin 2) (x : BatchInput P) (s : HState P R X) :
    Option (OTOutput P.Output) × HState P R X :=
  if i = 0 then
    match x, s.msgs with
    | .send msgs, none => (none, { s with msgs := some msgs })
    | _, _ => (none, s)
  else (none, s)

/-- A classical network call. -/
def hNet (F : SendF P X) (T : P.Table) : NetQ P → HState P R X → NetR P × HState P R X
  | .deliver i, s =>
    if i = 0 then
      match s.rOut with
      | some m => hSend F T s m
      | none => (none, s)
    else (none, s)
  | .read i, s => (if i = 0 then s.out else s.rOut, s)
  | .inject i m, s => if i = 0 then (none, s) else hSend F T { s with rOut := some m } m
  | .ro _, s => (none, s)

/-- **The classical activations of the hidden family**, with the main table `T` in hand. -/
def hStep (F : SendF P X) : (q : RQ P) → P.Table → HState P R X → RSpec P q × HState P R X
  | .inl (i, x), _, k => hInput i x k
  | .inr (.inl _), _, k => (.inl none, k)
  | .inr (.inr q), T, k => Prod.map .inr id (hNet F T q k)

variable (R) in
/-- **The core of a member of the hidden family.** The trigger is flight 6; the out-salt is `ζ`;
the bind table is `Hb`. -/
def hCore (F : SendF P X) : Core P (HState P R X) where
  cstep := hStep F
  bt k := k.Hb
  ζ k := k.ζ
  withSalt k n := k.relab k.x n
  trig k := k.phase.isDone

/-! ### The two members -/

/-- The honest flight 6 with difference `Δ`: `Y_{j,h} = M_{j,h} + H_out(ζ, j, h + uⱼ,
λ_{h+uⱼ}((B r)ⱼ))`. -/
def f6D (r : P.Row → P.L) (ζ : P.OutSalt) (T : P.Table) (Δ : P.L) (msgs : P.Pairs)
    (f5 : P.Flight5) : Fin P.n → ZMod 2 → P.M :=
  fun j h => msgs j h + T.out ζ j (h + f5.2 j) (lam P.π Δ (h + f5.2 j) (yj r f5 j))

variable (P) in
/-- The coin of the hidden core: the opposite tags `W` and the unselected final ciphertexts `oM`. -/
abbrev HX : Type := WTab P × (Fin P.n → P.M)

variable (P) in
/-- The rows-end sender: honest tags and flight 6 with the difference `Δ`. -/
def endF : SendF P (OddL P) where
  tags Δ r η T ρ := tagsD r η T Δ.1 ρ
  f6 Δ r ζ T msgs f5 := f6D r ζ T Δ.1 msgs f5

variable (P) in
/-- The hidden sender: the opposite tags are `W (η, ρ, ·)`; the unselected final ciphertexts are
`oM`. -/
def hidF : SendF P (HX P) where
  tags x r η T ρ := tagsO r η T (fun j => x.1 (η, ρ, j)) ρ
  f6 x r ζ T msgs f5 := hiddenF6 r ζ T msgs f5 x.2

variable (P R) in
/-- **The rows-end core.** -/
abbrev Cend : Core P (HState P R (OddL P)) := hCore R (endF P)

variable (P R) in
/-- **The hidden core.** -/
abbrev Chid : Core P (HState P R (HX P)) := hCore R (hidF P)

/-! ### The activations of two members correspond -/

/-- The flight that an activation `q` hands the sender, and the state from which the sender
processes it: `deliver 0` processes `rOut`; `inject 1 m` sets `rOut := m` and processes `m`. -/
def Proc (q : RQ P) (k : HState P R X) (m : Flight P) (kk : HState P R X) : Prop :=
  (q = .inr (.inr (.deliver 0)) ∧ k.rOut = some m ∧ kk = k) ∨
    (q = .inr (.inr (.inject 1 m)) ∧ kk = { k with rOut := some m })

theorem Proc.phase {q : RQ P} {k : HState P R X} {m kk} (h : Proc q k m kk) :
    kk.phase = k.phase ∧ kk.msgs = k.msgs ∧ kk.r = k.r ∧ kk.η = k.η ∧ kk.ξ = k.ξ ∧
      kk.ζ = k.ζ ∧ kk.x = k.x := by
  rcases h with ⟨-, -, rfl⟩ | ⟨-, rfl⟩ <;> exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

/-- An activation that hands the sender a flight ends in the state of that sender step. -/
theorem hStep_proc (F : SendF P X) {q : RQ P} {k : HState P R X} {m kk} (h : Proc q k m kk)
    (T : P.Table) : (hStep F q T k).2 = (hSend F T kk m).2 := by
  rcases h with ⟨rfl, hr, rfl⟩ | ⟨rfl, rfl⟩
  · simp only [hStep, hNet, ↓reduceIte, hr, Prod.map, id_eq]
  · simp only [hStep, hNet, Fin.one_eq_zero_iff, OfNat.ofNat_ne_one, ↓reduceIte, Prod.map, id_eq]

/-- A sender step on a relabelled state, from agreement of the values it computes. -/
theorem hSend_relab (F : SendF P X) (F' : SendF P Y) (T T' : P.Table) (s : HState P R X) (y : Y)
    (ζ' : P.OutSalt) (m : Flight P)
    (htags : ∀ f1 ρ, s.phase = .wait3 f1 → m = .f3 ρ →
      R.pkt T' s.r s.η s.ξ f1 ρ = R.pkt T s.r s.η s.ξ f1 ρ ∧
        F'.tags y s.r s.η T' ρ = F.tags s.x s.r s.η T ρ)
    (hf6 : ∀ f5 msgs, s.phase = .wait5 → m = .f5 f5 → s.msgs = some msgs →
      (ζ', F'.f6 y s.r ζ' T' msgs f5) = (s.ζ, F.f6 s.x s.r s.ζ T msgs f5)) :
    hSend F' T' (s.relab y ζ') m = ((hSend F T s m).1, (hSend F T s m).2.relab y ζ') := by
  obtain ⟨r, η, ξ, ζ, x, msgs, ph, out, Hb, h, rOut⟩ := s
  cases ph with
  | wait1 => cases m <;> rfl
  | wait3 f1 =>
    cases m with
    | f3 ρ =>
      obtain ⟨h1, h2⟩ := htags f1 ρ rfl rfl
      simp only [hSend, HState.relab] at h1 h2 ⊢
      rw [h1, h2]
    | _ => rfl
  | wait5 =>
    cases m with
    | f5 f5 =>
      cases msgs with
      | none => rfl
      | some msgs =>
        have h3 := hf6 f5 msgs rfl rfl rfl
        simp only [hSend, HState.relab] at h3 ⊢
        rw [h3]
    | _ => rfl
  | done f5 msgs' => cases m <;> rfl

/-- The phase after a sender step does not depend on the member, the table or the relabelling. -/
theorem hSend_phase (F : SendF P X) (F' : SendF P Y) (T T' : P.Table) (s : HState P R X) (y : Y)
    (ζ' : P.OutSalt) (m : Flight P) :
    (hSend F' T' (s.relab y ζ') m).2.phase = (hSend F T s m).2.phase := by
  obtain ⟨r, η, ξ, ζ, x, msgs, ph, out, Hb, h, rOut⟩ := s
  cases ph <;> cases m <;> cases msgs <;> rfl

/-- A sender step keeps the labels, the salts, the coins and the input-independent fields. -/
theorem hSend_keep (F : SendF P X) (T : P.Table) (s : HState P R X) (m : Flight P) :
    (hSend F T s m).2.r = s.r ∧ (hSend F T s m).2.η = s.η ∧ (hSend F T s m).2.ξ = s.ξ ∧
      (hSend F T s m).2.ζ = s.ζ ∧ (hSend F T s m).2.x = s.x ∧
      (hSend F T s m).2.msgs = s.msgs := by
  obtain ⟨r, η, ξ, ζ, x, msgs, ph, out, Hb, h, rOut⟩ := s
  cases ph <;> cases m <;> cases msgs <;> exact ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩

/-- After flight 6 the sender ignores every flight. -/
theorem hSend_done (F : SendF P X) (T : P.Table) (s : HState P R X) (m : Flight P)
    (hs : s.phase.isDone = true) : hSend F T s m = (none, s) := by
  obtain ⟨r, η, ξ, ζ, x, msgs, ph, out, Hb, h, rOut⟩ := s
  cases ph with
  | done f5 msgs' => cases m <;> rfl
  | _ => exact absurd hs (by simp [HPhase.isDone])

theorem hInput_relab (i : Fin 2) (x : BatchInput P) (s : HState P R X) (y : Y)
    (ζ' : P.OutSalt) :
    hInput i x (s.relab y ζ') = ((hInput i x s).1, (hInput i x s).2.relab y ζ') := by
  obtain ⟨r, η, ξ, ζ, x', msgs, ph, out, Hb, h, rOut⟩ := s
  rcases fin_two_cases i with rfl | rfl
  · cases x <;> cases msgs <;> rfl
  · rfl

theorem hInput_keep (i : Fin 2) (x : BatchInput P) (s : HState P R X) :
    (hInput i x s).2 = { s with msgs := (hInput i x s).2.msgs } := by
  obtain ⟨r, η, ξ, ζ, x', msgs, ph, out, Hb, h, rOut⟩ := s
  rcases fin_two_cases i with rfl | rfl
  · cases x <;> cases msgs <;> rfl
  · rfl

/-- **The activations of two members correspond**, on states that differ in the coin and the
out-salt, as soon as the sender steps they make correspond. -/
theorem hStep_relab (F : SendF P X) (F' : SendF P Y) (T T' : P.Table) (k : HState P R X) (y : Y)
    (ζ' : P.OutSalt) (q : RQ P)
    (hs : ∀ m kk, Proc q k m kk →
      hSend F' T' (kk.relab y ζ') m = ((hSend F T kk m).1, (hSend F T kk m).2.relab y ζ')) :
    hStep F' q T' (k.relab y ζ') = ((hStep F q T k).1, (hStep F q T k).2.relab y ζ') := by
  rcases q with ⟨i, x⟩ | x | (i | i | ⟨i, m⟩ | c)
  · exact hInput_relab i x k y ζ'
  · rfl
  · rcases fin_two_cases i with rfl | rfl
    · rcases hr : k.rOut with _ | m
      · have : (k.relab y ζ').rOut = none := hr
        simp only [hStep, hNet, ↓reduceIte, hr, this, Prod.map]
        rfl
      · have : (k.relab y ζ').rOut = some m := hr
        have h := hs m k (Or.inl ⟨rfl, hr, rfl⟩)
        simp only [hStep, hNet, ↓reduceIte, hr, this, Prod.map, h, id_eq]
    · rfl
  · rcases fin_two_cases i with rfl | rfl <;> rfl
  · rcases fin_two_cases i with rfl | rfl
    · rfl
    · have h := hs m _ (Or.inr ⟨rfl, rfl⟩)
      simp only [hStep, hNet, Fin.one_eq_zero_iff, OfNat.ofNat_ne_one, ↓reduceIte, Prod.map]
      exact congrArg (Prod.map Sum.inr id) h
  · rfl

/-- The phase after an activation does not depend on the member, the table or the relabelling. -/
theorem hStep_phase (F : SendF P X) (F' : SendF P Y) (T T' : P.Table) (k : HState P R X) (y : Y)
    (ζ' : P.OutSalt) (q : RQ P) :
    (hStep F' q T' (k.relab y ζ')).2.phase = (hStep F q T k).2.phase := by
  rcases q with ⟨i, x⟩ | x | (i | i | ⟨i, m⟩ | c)
  · show (hInput i x (k.relab y ζ')).2.phase = (hInput i x k).2.phase
    rw [hInput_relab]; rfl
  · rfl
  · rcases fin_two_cases i with rfl | rfl
    · rcases hr : k.rOut with _ | m
      · have : (k.relab y ζ').rOut = none := hr
        simp only [hStep, hNet, ↓reduceIte, hr, this, Prod.map]
        rfl
      · have : (k.relab y ζ').rOut = some m := hr
        simp only [hStep, hNet, ↓reduceIte, hr, this, Prod.map]
        exact hSend_phase F F' T T' k y ζ' m
    · rfl
  · rcases fin_two_cases i with rfl | rfl <;> rfl
  · rcases fin_two_cases i with rfl | rfl
    · rfl
    · simp only [hStep, hNet, Fin.one_eq_zero_iff, OfNat.ofNat_ne_one, ↓reduceIte, Prod.map]
      exact hSend_phase F F' T T' { k with rOut := some m } y ζ' m
  · rfl

/-- An activation keeps the labels, the salts and the coins. -/
theorem hStep_keep (F : SendF P X) (q : RQ P) (T : P.Table) (k : HState P R X) :
    (hStep F q T k).2.r = k.r ∧ (hStep F q T k).2.η = k.η ∧ (hStep F q T k).2.ξ = k.ξ ∧
      (hStep F q T k).2.ζ = k.ζ ∧ (hStep F q T k).2.x = k.x := by
  rcases q with ⟨i, x⟩ | x | (i | i | ⟨i, m⟩ | c)
  · simp only [hStep]; rw [hInput_keep]; exact ⟨rfl, rfl, rfl, rfl, rfl⟩
  · exact ⟨rfl, rfl, rfl, rfl, rfl⟩
  · rcases fin_two_cases i with rfl | rfl
    · rcases hr : k.rOut with _ | m
      · simp only [hStep, hNet, ↓reduceIte, hr, Prod.map]
        exact ⟨rfl, rfl, rfl, rfl, rfl⟩
      · simp only [hStep, hNet, ↓reduceIte, hr, Prod.map]
        obtain ⟨h1, h2, h3, h4, h5, -⟩ := hSend_keep F T k m
        exact ⟨h1, h2, h3, h4, h5⟩
    · exact ⟨rfl, rfl, rfl, rfl, rfl⟩
  · rcases fin_two_cases i with rfl | rfl <;> exact ⟨rfl, rfl, rfl, rfl, rfl⟩
  · rcases fin_two_cases i with rfl | rfl
    · exact ⟨rfl, rfl, rfl, rfl, rfl⟩
    · simp only [hStep, hNet, Fin.one_eq_zero_iff, OfNat.ofNat_ne_one, ↓reduceIte, Prod.map]
      obtain ⟨h1, h2, h3, h4, h5, -⟩ := hSend_keep F T { k with rOut := some m } m
      exact ⟨h1, h2, h3, h4, h5⟩
  · exact ⟨rfl, rfl, rfl, rfl, rfl⟩

/-- After flight 6 an activation keeps the phase. -/
theorem hStep_done_phase (F : SendF P X) (q : RQ P) (T : P.Table) (k : HState P R X)
    (hk : k.phase.isDone = true) : (hStep F q T k).2.phase = k.phase := by
  rcases q with ⟨i, x⟩ | x | (i | i | ⟨i, m⟩ | c)
  · simp only [hStep]; rw [hInput_keep]
  · rfl
  · rcases fin_two_cases i with rfl | rfl
    · rcases hr : k.rOut with _ | m
      · simp only [hStep, hNet, ↓reduceIte, hr, Prod.map, id_eq]
      · simp only [hStep, hNet, ↓reduceIte, hr, Prod.map, hSend_done F T k m hk, id_eq]
    · rfl
  · rcases fin_two_cases i with rfl | rfl <;> rfl
  · rcases fin_two_cases i with rfl | rfl
    · rfl
    · simp only [hStep, hNet, Fin.one_eq_zero_iff, OfNat.ofNat_ne_one, ↓reduceIte, Prod.map,
        hSend_done F T { k with rOut := some m } m hk, id_eq]
  · rfl

/-- A sender step that sets the trigger is a flight 5 in phase `wait5` with the input present. -/
theorem hSend_fire (F : SendF P X) (T : P.Table) (kk : HState P R X) (m : Flight P)
    (hk : kk.phase.isDone = false) (hd : (hSend F T kk m).2.phase.isDone = true) :
    ∃ f5 msgs, m = .f5 f5 ∧ kk.phase = .wait5 ∧ kk.msgs = some msgs := by
  obtain ⟨r', η', ξ', ζ'', x'', msgs'', ph', out', Hb', h', rOut'⟩ := kk
  cases ph' with
  | wait1 => cases m <;> simp [hSend, HPhase.isDone] at hd
  | wait3 f1 => cases m <;> simp [hSend, HPhase.isDone] at hd
  | wait5 =>
    cases m with
    | f5 f5 =>
      cases msgs'' with
      | none => simp [hSend, HPhase.isDone] at hd
      | some msgs' => exact ⟨f5, msgs', rfl, rfl, rfl⟩
    | _ => simp [hSend, HPhase.isDone] at hd
  | done f5 msgs' => simp [HPhase.isDone] at hk

/-- **An activation that sets the trigger** hands the sender a flight 5 in phase `wait5` with the
input present. -/
theorem hStep_fire (F : SendF P X) (q : RQ P) (T : P.Table) (k : HState P R X)
    (hk : k.phase.isDone = false) (hf : (hStep F q T k).2.phase.isDone = true) :
    ∃ f5 msgs kk, Proc q k (.f5 f5) kk ∧ k.phase = .wait5 ∧ k.msgs = some msgs := by
  have key : ∀ m kk, Proc q k m kk → ∃ f5 msgs kk, Proc q k (.f5 f5) kk ∧ k.phase = .wait5 ∧
      k.msgs = some msgs := by
    intro m kk hp
    rw [hStep_proc F hp T] at hf
    obtain ⟨hph, hms, -⟩ := hp.phase
    obtain ⟨f5, msgs, rfl, h1, h2⟩ := hSend_fire F T kk m (hph ▸ hk) hf
    exact ⟨f5, msgs, kk, hp, hph ▸ h1, hms ▸ h2⟩
  rcases q with ⟨i, x⟩ | x | (i | i | ⟨i, m⟩ | c)
  · simp only [hStep] at hf; rw [hInput_keep] at hf; exact absurd hf (by simp [hk])
  · exact absurd hf (by simp [hStep, hk])
  · rcases fin_two_cases i with rfl | rfl
    · rcases hr : k.rOut with _ | m
      · exact absurd hf (by simp [hStep, hNet, hk, hr])
      · exact key m k (Or.inl ⟨rfl, hr, rfl⟩)
    · exact absurd hf (by simp [hStep, hNet, hk])
  · rcases fin_two_cases i with rfl | rfl <;> exact absurd hf (by simp [hStep, hNet, hk])
  · rcases fin_two_cases i with rfl | rfl
    · exact absurd hf (by simp [hStep, hNet, hk])
    · exact key m _ (Or.inr ⟨rfl, rfl⟩)
  · exact absurd hf (by simp [hStep, hNet, hk])

/-- A flight 5 in phase `wait5` with the input present sets the trigger. -/
theorem hStep_fire_of_proc (F : SendF P X) {q : RQ P} {k : HState P R X} {f5 kk msgs}
    (hp : Proc q k (.f5 f5) kk) (hph : k.phase = .wait5) (hm : k.msgs = some msgs)
    (T : P.Table) : (hStep F q T k).2.phase = .done f5 msgs := by
  rw [hStep_proc F hp T]
  obtain ⟨hph', hm', -⟩ := hp.phase
  obtain ⟨r, η, ξ, ζ, x', msgs'', ph, out, Hb, h, rOut⟩ := kk
  simp only at hph' hm'
  subst hph' hm'
  rw [hph] at *
  rw [hm]
  rfl

/-- **The activations of two members correspond on an activation that does not set the
trigger**, when the packet and the tags agree. -/
theorem hStep_relab_noFire (F : SendF P X) (F' : SendF P Y) (T T' : P.Table) (k : HState P R X)
    (y : Y) (ζ' : P.OutSalt) (q : RQ P) (hnf : (hStep F q T k).2.phase.isDone = false)
    (htags : ∀ f1 ρ, k.phase = .wait3 f1 →
      R.pkt T' k.r k.η k.ξ f1 ρ = R.pkt T k.r k.η k.ξ f1 ρ ∧
        F'.tags y k.r k.η T' ρ = F.tags k.x k.r k.η T ρ) :
    hStep F' q T' (k.relab y ζ') = ((hStep F q T k).1, (hStep F q T k).2.relab y ζ') := by
  refine hStep_relab F F' T T' k y ζ' q fun m kk hp => ?_
  obtain ⟨hph, hms, hr, hη, hξ, -, hx⟩ := hp.phase
  refine hSend_relab F F' T T' kk y ζ' m (fun f1 ρ h1 _ => ?_) (fun f5 msgs h1 hm h2 => ?_)
  · rw [hr, hη, hξ, hx]; exact htags f1 ρ (hph ▸ h1)
  · subst hm
    have := hStep_fire_of_proc F hp (hph ▸ h1) (hms ▸ h2) T
    rw [this] at hnf
    exact absurd hnf (by simp [HPhase.isDone])

/-! ### The core is gated -/

/-- The tags of a member read the main table off the output domain. -/
def TagsGated (F : SendF P X) : Prop :=
  ∀ (x : X) r η (T T' : P.Table), (∀ a : P.Addr, a.1 ≠ .out → T' a = T a) →
    ∀ ρ, F.tags x r η T' ρ = F.tags x r η T ρ

/-- **Every member is gated**, for an admissible rows part and tags that read the main table off the
output domain. -/
theorem hCore_gated {F : SendF P X} (hR : R.Admissible) (hF : TagsGated F) :
    (hCore R F).Gated where
  ζ_withSalt _ _ := rfl
  bt_withSalt _ _ := rfl
  trig_withSalt _ _ := rfl
  read_gated q T T' k _ hf hT := by
    have hT' : ∀ a : P.Addr, a.1 ≠ .out → T' a = T a := fun a ha =>
      hT a fun h => ha (dom_eq_out_of_mem_outSlice h)
    have h := hStep_relab_noFire F F T T' k k.x k.ζ q hf fun f1 ρ _ =>
      ⟨hR T T' (fun a _ ha => hT' a ha) _ _ _ _ _, hF _ _ _ T T' hT' ρ⟩
    have hk := hStep_keep F q T k
    show hStep F q T' k = hStep F q T k
    rw [HState.relab_self, HState.relab_of_eq _ hk.2.2.2.2 hk.2.2.2.1] at h
    exact h
  fire_withSalt q T k n _ := congrArg HPhase.isDone (hStep_phase F F T T k k.x n q)
  step_withSalt q T k n _ hf := by
    have h := hStep_relab_noFire F F T T k k.x n q hf fun _ _ _ => ⟨rfl, rfl⟩
    show hStep F q T (k.relab k.x n) =
      ((hStep F q T k).1, (hStep F q T k).2.relab (hStep F q T k).2.x n)
    rw [(hStep_keep F q T k).2.2.2.2]
    exact h

theorem xj_congr {r : P.Row → P.L} {T T' : P.Table}
    (h : ∀ ρ : P.Seed, T' ⟨.checkExp, ρ⟩ = T ⟨.checkExp, ρ⟩) (ρ : P.Seed) (j : P.Check) :
    xj r T' ρ j = xj r T ρ j := by
  simp only [xj, Params.Table.columns, Params.Table.checkExp, h]
theorem endF_gated : TagsGated (endF P) := by
  intro Δ r η T T' hT ρ
  have hx := xj_congr (r := r) (fun ρ => hT ⟨.checkExp, ρ⟩ (by simp)) ρ
  funext j v
  show T' ⟨.bit, (η, ρ, j, v, lam P.π Δ.1 v (xj r T' ρ j))⟩ =
    T ⟨.bit, (η, ρ, j, v, lam P.π Δ.1 v (xj r T ρ j))⟩
  rw [hx j]
  exact hT _ (by simp)

theorem hidF_gated : TagsGated (hidF P) := by
  intro x r η T T' hT ρ
  have hx := xj_congr (r := r) (fun ρ => hT ⟨.checkExp, ρ⟩ (by simp)) ρ
  funext j v
  show (if v = P.π (xj r T' ρ j) then T' ⟨.bit, (η, ρ, j, v, xj r T' ρ j)⟩ else x.1 (η, ρ, j)) =
    (if v = P.π (xj r T ρ j) then T ⟨.bit, (η, ρ, j, v, xj r T ρ j)⟩ else x.1 (η, ρ, j))
  rw [hx j, hT _ (by simp)]

theorem Cend_gated (hR : R.Admissible) : (Cend P R).Gated := hCore_gated hR endF_gated

theorem Chid_gated (hR : R.Admissible) : (Chid P R).Gated := hCore_gated hR hidF_gated

/-! ### The initial law -/

variable (P R) in
/-- The coins of the core other than the family coin and the out-salt: base labels, salt, rows coin,
packet hash and digest coin. -/
abbrev HBase : Type := (P.Row → P.L) × P.Salt × R.Coin × P.BindTable × BitVec P.wb

/-- The initial core state from the base coins, the family coin and the out-salt. -/
def mkH (b : HBase P R) (x : X) (ζ : P.OutSalt) : HState P R X :=
  ⟨b.1, b.2.1, b.2.2.1, ζ, x, none, .wait1, none, b.2.2.2.1, b.2.2.2.2, none⟩

section Init

variable [Nonempty P.Salt] [Nonempty P.OutSalt]

variable (R) in
/-- The base coins: all uniform, except the rows coin, drawn by `R.coinS`. -/
noncomputable def baseS : ProbComp (HBase P R) := do
  let r ← ProbComp.uniform (P.Row → P.L)
  let η ← ProbComp.uniform P.Salt
  let ξ ← R.coinS
  let K ← ProbComp.uniform P.BindTable
  let h ← ProbComp.uniform (BitVec P.wb)
  return (r, η, ξ, K, h)

variable (R) in
/-- **The initial law of a core of the family**: the base coins, the family coin by `xS`, then the
out-salt, uniform. -/
noncomputable def kInit (xS : ProbComp X) : ProbComp (HState P R X) := do
  let b ← baseS R
  let x ← xS
  let ζ ← ProbComp.uniform P.OutSalt
  return mkH b x ζ

variable (R) in
/-- The same law before the out-salt is drawn, as an untriggered core (the out-salt is a dummy). -/
noncomputable def kInitU (F : SendF P X) (xS : ProbComp X) :
    ProbComp (SaltFlat.Untrig (hCore R F)) := do
  let b ← baseS R
  let x ← xS
  return ⟨mkH b x (Classical.arbitrary _), rfl⟩

/-- **The initial law draws the out-salt uniformly**, after an untriggered core. -/
theorem kInit_eval (F : SendF P X) (xS : ProbComp X) :
    (kInit R xS).eval = (kInitU R F xS).eval.bind fun k =>
      (PMF.uniformOfFintype P.OutSalt).map ((hCore R F).withSalt k.1) := by
  simp only [kInit, kInitU, ProbComp.eval_bind, ProbComp.eval_uniform, ProbComp.eval_pure,
    PMF.bind_bind, PMF.pure_bind, PMF.map]
  rfl

end Init

end EchoOT.BatchOTq.Receiver.Hidden
