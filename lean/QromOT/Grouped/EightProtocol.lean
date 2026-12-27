module

public import QromOT.Grouped.EightSampler
public import QromOT.Algebra.Label

/-! # Four messages with a sampled sender base

The sender derives the base from the zero branch after receiving the first
packet. The transmitted masks omit exactly this branch. The decoding
obligation is local to each selected seed, before any pad oracle is read.
-/

@[expose] public noncomputable section
namespace QromOT.BatchOT.Grouped.Eight.Protocol
open QromOT.BatchOT.Grouped.Eight.Ring
open scoped Classical
set_option maxHeartbeats 600000

abbrev Bit := ZMod 2
abbrev Salt := Bits 272
abbrev Nonce := Bits 576
abbrev Challenge := Bits 288
abbrev Digest := Bits 416
abbrev Msg := Bits 128
abbrev First (G : Type) := G → Layout.Packet Triple (Pad × Pad)
abbrev Rows (G : Type) := G × Index → Seed

structure Body (G : Type) where
  ξ : Nonce
  η : Salt
  heads : G → Head
  hints : G → Digit → Hint
  masks : G → {a : Digit // a ≠ 0} → Vector

structure Table (G J : Type) (n : ℕ) where
  matrix : G → Matrix
  offset : R × R
  outer : G → Digit → Pad → Triple
  inner : G → Digit → Triple → Pad → Pad
  shifts : Nonce → Digit → FieldVector
  pads : Nonce → Bank G
  first : First G → Digest
  bind : Body G → Digest
  challenge : Digest → Digest → Challenge
  tweak : Challenge → Seed
  checks : Challenge → J → G × Index → Bit
  tag : Salt → Challenge → J → Bit → Seed → Bit
  output : Salt → Fin n → Bit → Seed → Msg

structure Receiver (G SK : Type) (n : ℕ) where
  secret : G → SK
  choice : G → Digit
  z : G → Pad
  l : G → Pad
  matrix : Bits n

structure Sender (G : Type) where
  ξ : Nonce
  η : Salt
  coins : G → Coins
  difference : Seed
  ζ : Salt

variable {G J SK : Type} {n : ℕ} (T : Table G J n)
  (pub : Matrix → SK → Triple)
  (decode : R × R → SK → Head → Hint → FieldVector → Seed)
  (parity : Seed → Parity) (r : Receiver G SK n) (s : Sender G)

def first : First G := fun i => layout.hideKey (T.outer i) (T.inner i)
  (r.choice i) (pub (T.matrix i) (r.secret i)) (r.z i) (r.l i)

def keys (k : First G) (i : G) : Keys := fun a =>
  (layout.openKey (T.outer i) (T.inner i) (k i) a,T.shifts s.ξ a)

theorem selected_key (i : G) :
    (keys T s (first T pub r) i (r.choice i)).1 = pub (T.matrix i) (r.secret i) :=
  layout.open_hide _ _ add_self_eq_zero_of_zmod2 _ _ _ _

def drawn (k : First G) (i : G) :=
  draw (T.matrix i) T.offset (keys T s k i) (s.coins i)

def parts (k : First G) (i : G) (a : Digit) :=
  splitTail parity ((drawn T s k i).2 a)

def streams (k : First G) : G → Digit → Vector :=
  fun i a => T.pads s.ξ i a (parts T parity s k i a).2

def body (k : First G) (Δ : Seed) : Body G where
  ξ := s.ξ
  η := s.η
  heads := fun i => (drawn T s k i).1
  hints := fun i a => (parts T parity s k i a).1
  masks := fun i a => MaskTranslation.masks id 0 (streams T parity s k) Δ i a.val

def mask (L : Body G) (i : G) (a : Digit) : Vector :=
  if h : a = 0 then 0 else L.masks i ⟨a,h⟩

theorem all_masks (k : First G) (Δ : Seed) (i : G) (a : Digit) :
    mask (body T parity s k Δ) i a = MaskTranslation.masks id 0 (streams T parity s k) Δ i a := by
  unfold mask
  split
  · subst a
    funext j
    simp [MaskTranslation.masks,MaskTranslation.base,add_self_eq_zero_of_zmod2]
  · rfl

def base (k : First G) : Rows G := fun p => streams T parity s k p.1 0 p.2

def readSeed (L : Body G) (i : G) :=
  decode T.offset (r.secret i) (L.heads i) (L.hints i (r.choice i)) (T.shifts L.ξ (r.choice i))

def labels (L : Body G) (ρ : Challenge) : Rows G := fun p =>
  let a := r.choice p.1
  mask L p.1 a p.2 + T.pads L.ξ p.1 a (readSeed T decode r L p.1) p.2 + a p.2 • T.tweak ρ

def Decodes (k : First G) : Prop :=
  ∀ i, decode T.offset (r.secret i) (drawn T s k i).1 (parts T parity s k i (r.choice i)).1
    (T.shifts s.ξ (r.choice i)) = (parts T parity s k i (r.choice i)).2

def raw (r : Receiver G SK n) (p : G × Index) := r.choice p.1 p.2

variable {k : First G}

theorem labels_eq (hd : Decodes T decode parity r s k) (Δ : Seed) (ρ : Challenge) :
    labels T decode r (body T parity s k Δ) ρ =
      eff (base T parity s k) (fun _ => Δ + T.tweak ρ) (raw r) := by
  funext p
  have h (i : G) : readSeed T decode r (body T parity s k Δ) i =
      (parts T parity s k i (r.choice i)).2 := hd i
  simp only [labels,h,all_masks]
  exact recover_label (streams T parity s k) Δ (T.tweak ρ) p.1 (r.choice p.1) p.2

variable [Fintype G] (π : Seed →ₗ[ZMod 2] Bit)
  (B : Bits n → Fin n → G × Index → Bit)

abbrev Response (G J : Type) := Body G × (J → Bit → Bit)
abbrev Correction (n : ℕ) := Bits n × Bits n
abbrev Payload (n : ℕ) := Salt × (Fin n → Bit → Msg)

def rho (k : First G) (L : Body G) := T.challenge (T.first k) (T.bind L)

def respond (k : First G) : Response G J × Seed :=
  let L := body T parity s k s.difference
  let ρ := rho T k L
  let δ := s.difference + T.tweak ρ
  ((L,fun j v => T.tag s.η ρ j v (lam π δ v (mix (T.checks ρ j) (base T parity s k)))),δ)

def verify (k : First G) (R : Response G J) : Option (Rows G) :=
  let ρ := rho T k R.1
  let x := labels T decode r R.1 ρ
  if ∀ j, R.2 j (π (mix (T.checks ρ j) x)) =
      T.tag R.1.η ρ j (π (mix (T.checks ρ j) x)) (mix (T.checks ρ j) x)
    then some x else none

def correct (σ : Bits n) (x : Rows G) : Correction n :=
  (r.matrix,fun j => σ j + π (mix (B r.matrix j) x))

def send (k : First G) (δ : Seed) (M : Fin n → Bit → Msg) (u : Correction n) : Payload n :=
  (s.ζ,fun j h => M j h + T.output s.ζ j (h + u.2 j)
    (lam π δ (h + u.2 j) (mix (B u.1 j) (base T parity s k))))

def receive (σ : Bits n) (x : Rows G) (Y : Payload n) : Fin n → Msg :=
  fun j => Y.2 j (σ j) + T.output Y.1 j (σ j + (correct r π B σ x).2 j) (mix (B r.matrix j) x)

def run (σ : Bits n) (M : Fin n → Bit → Msg) : Option (Fin n → Msg) :=
  let k := first T pub r
  let R := respond T parity s π k
  (verify T decode r π k R.1).map fun x =>
    receive T r π B σ x (send T parity s π B k R.2 M (correct r π B σ x))

theorem extract (hd : Decodes T decode parity r s k) (ρ : Challenge) (σ : Bits n) :
    let x := labels T decode r (body T parity s k (T.tweak ρ)) ρ
    let u := correct r π B σ x
    (fun j => u.2 j + π (mix (B u.1 j) (base T parity s k))) = σ := by
  have h : labels T decode r (body T parity s k (T.tweak ρ)) ρ = base T parity s k := by
    rw [labels_eq T decode parity r s hd]
    funext p
    simp [eff,add_self_eq_zero_of_zmod2]
  rw [h]
  funext j
  simp [correct,add_assoc,add_self_eq_zero_of_zmod2]

theorem verifies (hd : Decodes T decode parity r s k)
    (odd : π s.difference = 1) (even : ∀ ρ, π (T.tweak ρ) = 0) :
    let R := respond T parity s π k
    verify T decode r π k R.1 = some (eff (base T parity s k) (fun _ => R.2) (raw r)) := by
  let ρ := rho T k (body T parity s k s.difference)
  have he := labels_eq T decode parity r s hd s.difference ρ
  have ho : π (s.difference + T.tweak ρ) = 1 := by rw [map_add,odd,even,add_zero]
  dsimp only [verify,respond]
  rw [ite_eq_left]
  · exact congrArg some he
  · intro j
    rw [honest_check π ho _ (base T parity s k) (raw r) (congrArg (mix (T.checks ρ j)) he)]
    rfl

theorem run_correct (hd : Decodes T decode parity r s (first T pub r))
    (odd : π s.difference = 1) (even : ∀ ρ, π (T.tweak ρ) = 0)
    (σ : Bits n) (M : Fin n → Bit → Msg) :
    run T pub decode parity r s π B σ M = some (fun j => M j (σ j)) := by
  unfold run
  dsimp only
  rw [verifies T decode parity r s π hd odd even, Option.map_some]
  apply congrArg some
  funext j
  let k := first T pub r
  let δ := (respond T parity s π k).2
  have ho : π δ = 1 := by dsimp only [δ,respond]; rw [map_add,odd,even,add_zero]
  let x := eff (base T parity s k) (fun _ => δ) (raw r)
  exact honest_recover π add_self_eq_zero_of_zmod2 (T.output s.ζ j) (M j) ho
    (B r.matrix j) (base T parity s k) (raw r) rfl (σ := σ j)
    (u := (correct r π B σ x).2 j) rfl

end QromOT.BatchOT.Grouped.Eight.Protocol
