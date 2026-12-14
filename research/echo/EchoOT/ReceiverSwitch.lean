module

public import EchoOT.Delivery
public import EchoOT.ProofInterface
public import EchoOT.ReceiverPrefix
public import CslibFrontier.Probability.PMF.Map
public import CslibFrontier.Probability.StatisticalDistance.Product
public import CslibFrontier.Probability.StatisticalDistance.TotalVariation
import all EchoOT.SplitEcho

/-!
# Ciphertext and echo switches for a corrupt Echo OT receiver

An analysis branch is selected after the measured first flight, from the actual reconstructed
keys. Both endpoint games still use the original encryption algorithm on both branches.
In the middle games the analysis branch has uniform challenge and payload ciphertexts.
The same witness-free proof program processes the actual challenge packet throughout.
-/

public section

namespace EchoOT.ReceiverSwitch

open Finset Cslib.Quantum
open Cslib.Probability (CloseTo closeTo_of_dist_le_ofReal closeTo_ofReal_iff_dist_le)
open Cslib.Probability.PMF
open ReceiverPrefix (Setup Key Column Hiding columnDistance)
open scoped BigOperators Classical ENNReal Cslib.Probability.PMF

variable {q N n : ℕ} [Fact q.Prime]

abbrev Bits := PackedRegev.Bits
abbrev Cipher (q n m g : ℕ) := PackedRegev.Cipher (ZMod q) n (PackedRegev.Columns m g)
abbrev Coins (N m g : ℕ) := PackedRegev.CoinMatrix N (PackedRegev.Columns m g)

/-- Reindex the packed ciphertext by columns, leaving every wire value unchanged. -/
@[expose] def cipherColumns (q n c : ℕ) :
    PackedRegev.Cipher (ZMod q) n c ≃ (Fin c → Column q n) where
  toFun C a := (fun j => C.1 j a, C.2 a)
  invFun x := (fun j a => (x a).1 j, fun a => (x a).2)
  left_inv := by rintro ⟨u, v⟩; rfl
  right_inv := by intro x; rfl

private def coinColumns (N c : ℕ) :
    PackedRegev.CoinMatrix N c ≃ (Fin c → Bits N) where
  toFun Y a i := Y i a
  invFun x i a := x a i
  left_inv := fun _ => rfl
  right_inv := fun _ => rfl

private def shift (d : ZMod q) : Column q n ≃ Column q n where
  toFun c := (c.1, c.2 + d)
  invFun c := (c.1, c.2 - d)
  left_inv := by rintro ⟨u, v⟩; simp
  right_inv := by rintro ⟨u, v⟩; simp

/-- The law used by the sender, including the uniform binary coin matrix for the
possibly padded last block. -/
@[expose] noncomputable def encryptLaw {m : ℕ} (A : Setup q N n) (D : ZMod q)
    (p : Key q N) (g : ℕ) (r : Bits m) : PMF (Cipher q n m g) :=
  (uniformOfFintype (Coins N m g)).map (PackedRegev.encrypt A D p g r)

private theorem column_dist (A : Setup q N n) (p : Key q N) :
    dist ((uniformOfFintype (Bits N)).map (ReceiverPrefix.baseColumn A p))
        (uniformOfFintype (Column q n)) = (columnDistance A p : ℝ) := by
  rw [Cslib.Probability.PMF.dist_eq, columnDistance]
  simp only [Rat.cast_div, Rat.cast_sum, Rat.cast_abs,
    uniformOfFintype_map_apply, Nat.card_eq_fintype_card, Fintype.card_subtype,
    uniformOfFintype_apply, ENNReal.toReal_div, ENNReal.toReal_inv, ENNReal.toReal_natCast]
  norm_num

private theorem encryptLaw_columns {m : ℕ} (A : Setup q N n) (D : ZMod q)
    (p : Key q N) (g : ℕ) (r : Bits m) :
    (encryptLaw A D p g r).map (cipherColumns q n (PackedRegev.Columns m g)) =
      pi (fun a : Fin (PackedRegev.Columns m g) =>
        ((uniformOfFintype (Bits N)).map (ReceiverPrefix.baseColumn A p)).map
          (shift (n := n) (D * PackedRegev.pack g (fun j => PackedRegev.bit (r j)) a.val))) := by
  let f (a : Fin (PackedRegev.Columns m g)) (y : Bits N) :=
    shift (n := n) (D * PackedRegev.pack g (fun j => PackedRegev.bit (r j)) a.val)
      (ReceiverPrefix.baseColumn A p y)
  simp_rw [PMF.map_comp]
  change _ = pi (fun a => (uniformOfFintype (Bits N)).map (f a))
  rw [pi_map, pi_uniformOfFintype,
    ← uniformOfFintype_map_equiv (coinColumns N (PackedRegev.Columns m g)), PMF.map_comp]
  unfold encryptLaw
  rw [PMF.map_comp]
  rfl

/-- Replacing all independent columns of one encryption costs at most their sum of
distances. The bound is uniform in the plaintext and in the choice of padding. -/
theorem encryptLaw_close {m : ℕ} (A : Setup q N n) (D : ZMod q) (p : Key q N)
    (g : ℕ) (r : Bits m) {δ : ℚ} (hδ : 0 ≤ δ) (hide : Hiding A p δ) :
    CloseTo (encryptLaw A D p g r) (uniformOfFintype (Cipher q n m g))
      (ENNReal.ofReal ((PackedRegev.Columns m g : ℝ) * (δ : ℝ))) := by
  have δreal : 0 ≤ (δ : ℝ) := by exact_mod_cast hδ
  let e := cipherColumns q n (PackedRegev.Columns m g)
  have base : CloseTo ((uniformOfFintype (Bits N)).map (ReceiverPrefix.baseColumn A p))
      (uniformOfFintype (Column q n)) (ENNReal.ofReal δ) := by
    apply closeTo_of_dist_le_ofReal
    rw [column_dist]
    exact_mod_cast hide
  let law (a : Fin (PackedRegev.Columns m g)) :=
    ((uniformOfFintype (Bits N)).map (ReceiverPrefix.baseColumn A p)).map
      (shift (n := n) (D * PackedRegev.pack g (fun j => PackedRegev.bit (r j)) a.val))
  have distColumn (a : Fin (PackedRegev.Columns m g)) :
      dist (law a) (uniformOfFintype (Column q n)) ≤ (δ : ℝ) := by
    apply (closeTo_ofReal_iff_dist_le δreal).mp
    simpa only [law, uniformOfFintype_map_equiv] using
      base.map (shift (n := n) (D * PackedRegev.pack g (fun j => PackedRegev.bit (r j)) a.val))
  have distTuple : dist (pi law)
      (pi (fun _ => uniformOfFintype (Column q n))) ≤
        (PackedRegev.Columns m g : ℝ) * (δ : ℝ) := by
    calc
      _ ≤ ∑ a, dist (law a) (uniformOfFintype (Column q n)) := dist_pi_le_sum _ _
      _ ≤ ∑ _ : Fin (PackedRegev.Columns m g), (δ : ℝ) :=
        sum_le_sum fun a _ => distColumn a
      _ = _ := by simp
  have closeTuple := closeTo_of_dist_le_ofReal distTuple
  rw [pi_uniformOfFintype, ← encryptLaw_columns] at closeTuple
  have mapped := closeTuple.map e.symm
  have idLaw : (encryptLaw A D p g r).map (fun x => x) = encryptLaw A D p g r := PMF.map_id _
  simpa only [e, PMF.map_comp, Function.comp_def, Equiv.symm_apply_apply, idLaw,
    uniformOfFintype_map_equiv] using mapped

/-- The selected branch is a device for comparing games after the first flight.
This deterministic selection does not enter the split simulator. -/
@[expose] noncomputable def hidingBranch (A : Setup q N n) (p : Real.Branches (Key q N))
    (δ : ℚ) : Option Bool :=
  if Hiding A (p false) δ then some false
  else if Hiding A (p true) δ then some true else none

theorem hidingBranch_valid (A : Setup q N n) (p : Real.Branches (Key q N)) (δ : ℚ)
    (h : Bool) (chosen : hidingBranch A p δ = some h) : Hiding A (p h) δ := by
  unfold hidingBranch at chosen
  split at chosen
  · cases chosen
    assumption
  · split at chosen
    · cases chosen
      assumption
    · cases chosen

theorem hidingBranch_none (A : Setup q N n) (p : Real.Branches (Key q N)) (δ : ℚ) :
    hidingBranch A p δ = none ↔ ∀ b, ¬ Hiding A (p b) δ := by
  classical
  rw [Bool.forall_bool]
  unfold hidingBranch
  by_cases h₀ : Hiding A (p false) δ <;> by_cases h₁ : Hiding A (p true) δ <;>
    simp [h₀, h₁]

section Echo

inductive Mode
  | common
  | split

/-- The visible value belongs to the branch other than the hiding branch. -/
@[expose] def branchValue {X : Type} (h : Bool) (visible hidden : X) (b : Bool) : X :=
  if b = h then hidden else visible

/-- At the split endpoint this is just a relabeling of two independent uniform draws. -/
def branchValuesEquiv (X : Type) (h : Bool) : X × X ≃ Real.Branches X where
  toFun rs := branchValue h rs.1 rs.2
  invFun r := (r (!h), r h)
  left_inv := by cases h <;> intro rs <;> rfl
  right_inv := by cases h <;> intro r <;> funext b <;> cases b <;> rfl

@[expose] def echoChoice {X : Type} [DecidableEq X] (mode : Mode) (h : Bool)
    (visible hidden : X) (echo : Option X) : Option Bool :=
  match echo with
  | none => none
  | some x =>
    match mode with
    | .common => if x = visible then some (!h) else none
    | .split => SplitEcho.extract (branchValue h visible hidden false)
      (branchValue h visible hidden true) x

@[expose] def hiddenEvent {X : Type} (visible : X) (echo : Option X) (hidden : X) : Prop :=
  hidden = visible ∨ echo = some hidden

/-- A good echo agrees with the common-plaintext endpoint. A missing or malformed echo
aborts in both games. Ties are included in the exceptional set. -/
theorem echoChoice_agrees {X : Type} [DecidableEq X] (h : Bool)
    (visible hidden : X) (echo : Option X) (good : ¬ hiddenEvent visible echo hidden) :
    echoChoice .split h visible hidden echo = echoChoice .common h visible hidden echo := by
  have distinct : hidden ≠ visible := fun eq => good (Or.inl eq)
  cases echo with
  | none => rfl
  | some x =>
    have miss : x ≠ hidden := fun eq => good (Or.inr (congrArg some eq))
    cases h
    · simpa only [echoChoice, branchValue, Bool.true_eq_false, ↓reduceIte, Bool.not_false,
        SplitEcho.select.eq_def] using
        SplitEcho.extract_off_hidden_echo hidden visible x true distinct miss
    · simpa only [echoChoice, branchValue, Bool.false_eq_true, ↓reduceIte, Bool.not_true,
        SplitEcho.select.eq_def] using
        SplitEcho.extract_off_hidden_echo visible hidden x false distinct.symm miss

private theorem hiddenEvent_count {X : Type} [Fintype X] [DecidableEq X]
    (visible : X) (echo : Option X) :
    (univ.filter (hiddenEvent visible echo)).card ≤ 2 := by
  cases echo with
  | none =>
    have sub : univ.filter (hiddenEvent visible none) ⊆ {visible} := by
      intro h hm
      simpa [hiddenEvent] using (mem_filter.mp hm).2
    exact (card_le_card sub).trans (by simp)
  | some x =>
    have sub : univ.filter (hiddenEvent visible (some x)) ⊆ {visible, x} := by
      intro h hm
      simpa [hiddenEvent, eq_comm] using (mem_filter.mp hm).2
    exact (card_le_card sub).trans ((card_insert_le _ _).trans (by simp))

/-- At most two hidden strings are exceptional on a fixed measured echo history.
The signed scores may already contain that history's quantum branch weight. -/
theorem hiddenEcho_gap {m : ℕ} (visible : Bits m) (echo : Option (Bits m))
    (mass : ℝ) (f g : Bits m → ℝ)
    (bounds : ∀ x, 0 ≤ f x ∧ f x ≤ mass ∧ 0 ≤ g x ∧ g x ≤ mass)
    (same : ∀ x, ¬ hiddenEvent visible echo x → f x = g x) :
    |ProofInterface.average (uniformOfFintype (Bits m)) f -
      ProofInterface.average (uniformOfFintype (Bits m)) g| ≤
      2 / (2 : ℝ) ^ m * mass := by
  classical
  have card : Fintype.card (Bits m) = 2 ^ m := by simp [Bits, PackedRegev.Bits]
  have constant (x : Bits m) :
      ((uniformOfFintype (Bits m)) x).toReal = ((2 : ℝ) ^ m)⁻¹ := by
    simp only [uniformOfFintype_apply, ENNReal.toReal_inv, ENNReal.toReal_pow,
      ENNReal.toReal_ofNat, card, Nat.cast_pow, Nat.cast_ofNat]
  let weight := ((2 : ℝ) ^ m)⁻¹
  have wnonneg : 0 ≤ weight := by positivity
  have mnonneg : 0 ≤ mass := ((bounds visible).1).trans (bounds visible).2.1
  have pt (x) : |f x - g x| ≤ if hiddenEvent visible echo x then mass else 0 := by
    split
    · obtain ⟨hf, hf', hg, hg'⟩ := bounds x
      exact abs_le.mpr ⟨by linarith, by linarith⟩
    · simp [same x (by assumption)]
  unfold ProofInterface.average
  simp_rw [constant]
  rw [← mul_sum, ← mul_sum, ← mul_sub, abs_mul, abs_of_nonneg wnonneg]
  have sums : |(∑ x, f x) - ∑ x, g x| ≤ (2 : ℝ) * mass := by
    rw [← sum_sub_distrib]
    calc
      _ ≤ ∑ x, |f x - g x| := abs_sum_le_sum_abs _ _
      _ ≤ ∑ x, if hiddenEvent visible echo x then mass else 0 :=
        sum_le_sum fun x _ => pt x
      _ = ((univ.filter (hiddenEvent visible echo)).card : ℝ) * mass := by
        rw [← sum_filter, sum_const, nsmul_eq_mul]
      _ ≤ _ := mul_le_mul_of_nonneg_right (by exact_mod_cast hiddenEvent_count visible echo) mnonneg
  calc
    _ ≤ weight * (2 * mass) := mul_le_mul_of_nonneg_left sums wnonneg
    _ = _ := by simp only [weight, div_eq_inv_mul, mul_assoc]

/-- The common endpoint encrypts both offers. The split endpoint forwards only
the selected ideal output and uses zero on the other branch. -/
@[expose] def payloadMessages {X : Type} (mode : Mode) (choice : Bool)
    (zero : X) (offer : Real.Branches X) : Real.Branches X :=
  match mode with
  | .common => offer
  | .split => fun b => if b = choice then offer choice else zero

/-- The late-offer adapter uses the actual ideal OT receiver port and matches the
split controller's payload plaintexts. -/
theorem delivered_payloads {X Y : Type} [DecidableEq X] (zero : Y) (r₀ r₁ echo : X)
    (b : Bool) (offer : Real.Branches Y) (choice : SplitEcho.extract r₀ r₁ echo = some b) :
    Delivery.finish zero r₀ r₁ echo (offer false) (offer true) =
      (.encryptPayloads (payloadMessages .split b zero offer false)
        (payloadMessages .split b zero offer true), .closed) := by
  rw [Delivery.unique_match_delivers _ _ _ _ _ _ _ choice]
  cases b <;> rfl

end Echo

section Replay

open ProofInterface (average)

private theorem average_bounds {X : Type} [Fintype X] (draw : PMF X) (f : X → ℝ)
    {mass : ℝ} (h : ∀ x, 0 ≤ f x ∧ f x ≤ mass) :
    0 ≤ average draw f ∧ average draw f ≤ mass :=
  ⟨(ProofInterface.average_const draw 0).symm.le.trans
    (ProofInterface.average_mono draw fun x => (h x).1),
    (ProofInterface.average_mono draw fun x => (h x).2).trans
      (ProofInterface.average_const draw mass).le⟩

private theorem average_comm {X Y : Type} [Fintype X] [Fintype Y]
    (x : PMF X) (y : PMF Y) (f : X → Y → ℝ) :
    average x (fun i => average y (f i)) = average y (fun j => average x (fun i => f i j)) := by
  simp only [average, mul_sum]
  rw [sum_comm]
  exact sum_congr rfl fun j _ => sum_congr rfl fun i _ => mul_left_comm _ _ _

private theorem average_sum {X Y : Type} [Fintype X] [Fintype Y]
    (draw : PMF X) (f : X → Y → ℝ) :
    average draw (fun i => ∑ j, f i j) = ∑ j, average draw (fun i => f i j) := by
  simp only [average, mul_sum]
  exact sum_comm

private theorem average_close_scaled {X : Type} [Fintype X] {draw₀ draw₁ : PMF X}
    {loss mass : ℝ} (loss_nonneg : 0 ≤ loss) (mass_nonneg : 0 ≤ mass)
    (close : CloseTo draw₀ draw₁ (ENNReal.ofReal loss)) (f : X → ℝ)
    (h : ∀ x, 0 ≤ f x ∧ f x ≤ mass) :
    |average draw₀ f - average draw₁ f| ≤ loss * mass := by
  rcases eq_or_lt_of_le mass_nonneg with zero | pos
  · have fzero : f = fun _ => 0 := by
      funext x
      exact le_antisymm ((h x).2.trans_eq zero.symm) (h x).1
    simp [fzero, ← zero, ProofInterface.average_const]
  · let ε := NNReal.mk loss loss_nonneg
    have cast : (ε : ENNReal) = ENNReal.ofReal loss :=
      (ENNReal.ofReal_eq_coe_nnreal loss_nonneg).symm
    have tv : CloseTo draw₀ draw₁ ε := cast ▸ close
    have scaled := ProofInterface.average_close tv (fun x => f x / mass)
      (fun x => div_nonneg (h x).1 mass_nonneg)
      (fun x => (div_le_iff₀ pos).mpr (by simpa using (h x).2))
    have avgDiv (draw : PMF X) :
        average draw (fun x => f x / mass) = average draw f / mass := by
      simp only [average, mul_div_assoc, sum_div]
    simp only [avgDiv, ← sub_div, abs_div, abs_of_nonneg mass_nonneg] at scaled
    exact (div_le_iff₀ pos).mp scaled

/-- Conditional on both plaintexts, the encryption tapes on the two branches are
independent. The switch affects just the analysis branch. -/
@[expose] noncomputable def pairLaw {u : ℕ} (A : Setup q N n) (D : ZMod q)
    (p : Real.Branches (Key q N)) (g : ℕ) (h mask : Bool) (msg : Real.Branches (Bits u)) :
    PMF (Real.Branches (Cipher q n u g)) :=
  pi (fun b : Bool => if mask && (b == h) then uniformOfFintype (Cipher q n u g)
    else encryptLaw A D (p b) g (msg b))

/-- The endpoint law is the original pair of encryptions on independent tapes.
The public ciphertext law at an endpoint has no analysis-branch parameter. -/
theorem pairLaw_unmasked {u : ℕ} (A : Setup q N n) (D : ZMod q)
    (p : Real.Branches (Key q N)) (g : ℕ) (h : Bool) (msg : Real.Branches (Bits u)) :
    pairLaw A D p g h false msg =
      (uniformOfFintype (Real.Branches (Coins N u g))).map
        (fun Y b => PackedRegev.encrypt A D (p b) g (msg b) (Y b)) := by
  unfold pairLaw
  simp only [Bool.false_and, Bool.false_eq_true, ite_false, encryptLaw]
  rw [pi_map, pi_uniformOfFintype]

theorem pairLaw_close {u : ℕ} (A : Setup q N n) (D : ZMod q)
    (p : Real.Branches (Key q N)) (g : ℕ) (h : Bool) (msg : Real.Branches (Bits u))
    {δ : ℚ} (hδ : 0 ≤ δ) (hide : Hiding A (p h) δ) :
    CloseTo (pairLaw A D p g h false msg) (pairLaw A D p g h true msg)
      (ENNReal.ofReal ((PackedRegev.Columns u g : ℝ) * (δ : ℝ))) := by
  have nonneg : 0 ≤ (PackedRegev.Columns u g : ℝ) * (δ : ℝ) := by
    have : 0 ≤ (δ : ℝ) := by exact_mod_cast hδ
    positivity
  have one := (closeTo_ofReal_iff_dist_le nonneg).mp (encryptLaw_close A D (p h) g (msg h) hδ hide)
  apply closeTo_of_dist_le_ofReal
  unfold pairLaw
  refine (dist_pi_le_sum _ _).trans ?_
  cases h <;> simpa [Fintype.sum_bool] using one

private theorem masked_payLaw {ℓ : ℕ} (A : Setup q N n) (D : ZMod q)
    (p : Real.Branches (Key q N)) (g : ℕ) (h : Bool) (msg : Real.Branches (Bits ℓ)) :
    pairLaw A D p g h true (payloadMessages .common (!h) 0 msg) =
      pairLaw A D p g h true (payloadMessages .split (!h) 0 msg) := by
  unfold pairLaw
  congr 1
  funext b
  cases h <;> cases b <;> rfl

inductive PayloadNotice (Cipher : Type)
  | abort
  | waiting
  | sent (ciphertexts : Real.Branches Cipher)

inductive Missing
  | idle
  | abort

@[expose] def Missing.notice {Cipher : Type} : Missing → PayloadNotice Cipher
  | .idle => .waiting
  | .abort => .abort

abbrev Statement (q N n m g : ℕ) :=
  Real.Branches (Key q N) × Real.Branches (Key q N) × Real.Branches (Cipher q n m g)

abbrev Packet (q n m g : ℕ) (Proof : Type) := Real.Branches (Cipher q n m g) × Proof

/-- The continuation starts with the retained state and the proof packet. Subsequent
classical observations determine the echo and the timing and value of the offer.
No ciphertext generation mode, analysis branch or private challenge enters these methods. -/
structure Replay (A Z E L T Proof : Type) (q n m ℓ g width : ℕ)
    [Fintype A] [Fintype Z] [Fintype E] [Fintype L] [Fintype T] where
  echoes : Packet q n m g Proof → MeasuredQueries.Schedule A width Z E
  echo : E → Option (Bits m)
  missingEcho : E → Missing := fun _ => .abort
  offers : Packet q n m g Proof → E → MeasuredQueries.Schedule A width Z L
  offer : L → Option (Real.Branches (Bits ℓ))
  missingOffer : L → Missing := fun _ => .idle
  suffix : Packet q n m g Proof → E → Option L → PayloadNotice (Cipher q n ℓ g) →
    MeasuredQueries.Schedule A width Z T
  accepts : Packet q n m g Proof → E → Option L → PayloadNotice (Cipher q n ℓ g) → T →
    Finset (MeasuredQueries.Basis A width Z)

variable {Q V Z E L T Proof PC SC : Type} {m ℓ g width : ℕ}
variable [Fintype Q] [Fintype Z] [Fintype E] [Fintype L] [Fintype T]

abbrev Address (q N : ℕ) (Q : Type) := Key q N ⊕ Q
abbrev Wires (q N : ℕ) (Q Z : Type) (width : ℕ) [Fact q.Prime] [Fintype Q] [Fintype Z] :=
  Hybrid.Registers (Address q N Q) width Z
abbrev EchoReplay (q N n m ℓ g width : ℕ) (Q Z E L T Proof : Type)
    [Fact q.Prime] [Fintype Q] [Fintype Z] [Fintype E] [Fintype L] [Fintype T] :=
  Replay (Address q N Q) Z E L T Proof q n m ℓ g width

namespace Replay

variable (R : EchoReplay q N n m ℓ g width Q Z E L T Proof)

@[expose] noncomputable def finish (G : Address q N Q → BitVec width)
    (packet : Packet q n m g Proof) (e : E) (offer : Option L)
    (notice : PayloadNotice (Cipher q n ℓ g)) (ψ : Wires q N Q Z width) : ℝ :=
  ∑ t, measureProb (MeasuredQueries.branch G ψ (R.suffix packet e offer notice) t)
    (R.accepts packet e offer notice t)

theorem finish_bounds (G : Address q N Q → BitVec width) (packet : Packet q n m g Proof)
    (e : E) (offer : Option L) (notice : PayloadNotice (Cipher q n ℓ g))
    (ψ : Wires q N Q Z width) :
    0 ≤ R.finish G packet e offer notice ψ ∧ R.finish G packet e offer notice ψ ≤ ‖ψ‖ ^ 2 := by
  constructor
  · exact sum_nonneg fun _ _ => measureProb_nonneg _ _
  · exact (sum_le_sum fun _ _ => (measureProb_le_measureProb_univ _ _).trans_eq
      (measureProb_univ _)).trans_eq (MeasuredQueries.branch_total _ G ψ)

@[expose] def failedEchoNotice (e : E) : PayloadNotice (Cipher q n ℓ g) :=
  match R.echo e with
  | none => (R.missingEcho e).notice
  | some _ => .abort

/-- The offer may be retained from before the echo or measured later in the interaction.
The history distinguishes an undelivered packet from a delivered malformed one.
Every path keeps running with the current table. -/
@[expose] noncomputable def afterEcho (A : Setup q N n) (D : ZMod q)
    (p : Real.Branches (Key q N)) (mode : Mode) (h mask : Bool)
    (G : Address q N Q → BitVec width) (packet : Packet q n m g Proof) (e : E)
    (choice : Option Bool) (ψ : Wires q N Q Z width) : ℝ :=
  match choice with
  | none => R.finish G packet e none (R.failedEchoNotice e) ψ
  | some b => ∑ l : L,
    let next := MeasuredQueries.branch G ψ (R.offers packet e) l
    match R.offer l with
    | none => R.finish G packet e (some l) (R.missingOffer l).notice next
    | some inputs =>
      average (pairLaw A D p g h mask (payloadMessages mode b 0 inputs)) fun c =>
        R.finish G packet e (some l) (.sent c) next

theorem afterEcho_bounds (A : Setup q N n) (D : ZMod q) (p : Real.Branches (Key q N))
    (mode : Mode) (h mask : Bool) (G : Address q N Q → BitVec width)
    (packet : Packet q n m g Proof) (e : E) (choice : Option Bool)
    (ψ : Wires q N Q Z width) :
    0 ≤ R.afterEcho A D p mode h mask G packet e choice ψ ∧
      R.afterEcho A D p mode h mask G packet e choice ψ ≤ ‖ψ‖ ^ 2 := by
  cases choice with
  | none => exact R.finish_bounds G packet e none (R.failedEchoNotice e) ψ
  | some b =>
    unfold afterEcho
    let next l := MeasuredQueries.branch G ψ (R.offers packet e) l
    have bounds (l : L) : 0 ≤ (match R.offer l with
      | none => R.finish G packet e (some l) (R.missingOffer l).notice (next l)
      | some inputs => average (pairLaw A D p g h mask (payloadMessages mode b 0 inputs))
        (fun c => R.finish G packet e (some l) (.sent c) (next l))) ∧
      (match R.offer l with
      | none => R.finish G packet e (some l) (R.missingOffer l).notice (next l)
      | some inputs => average (pairLaw A D p g h mask (payloadMessages mode b 0 inputs))
        (fun c => R.finish G packet e (some l) (.sent c) (next l))) ≤ ‖next l‖ ^ 2 := by
      cases R.offer l with
      | none => exact R.finish_bounds G packet e (some l) (R.missingOffer l).notice (next l)
      | some inputs => exact average_bounds _ _ fun c =>
        R.finish_bounds G packet e (some l) (.sent c) (next l)
    exact ⟨sum_nonneg (fun l _ => (bounds l).1),
      (sum_le_sum fun l _ => (bounds l).2).trans_eq (MeasuredQueries.branch_total _ G ψ)⟩

/-- Payload masking is valid even if the caller chooses the offer after the echo.
The masking loss is multiplied by the incoming branch weight. -/
theorem afterEcho_mask_gap (A : Setup q N n) (D : ZMod q) (p : Real.Branches (Key q N))
    (mode : Mode) (h : Bool) (G : Address q N Q → BitVec width)
    (packet : Packet q n m g Proof) (e : E) (choice : Option Bool)
    (ψ : Wires q N Q Z width) {δ : ℚ} (hδ : 0 ≤ δ) (hide : Hiding A (p h) δ) :
    |R.afterEcho A D p mode h false G packet e choice ψ -
        R.afterEcho A D p mode h true G packet e choice ψ| ≤
      ((PackedRegev.Columns ℓ g : ℝ) * (δ : ℝ)) * ‖ψ‖ ^ 2 := by
  have δreal : 0 ≤ (δ : ℝ) := by exact_mod_cast hδ
  let loss := (PackedRegev.Columns ℓ g : ℝ) * (δ : ℝ)
  have loss_nonneg : 0 ≤ loss := mul_nonneg (by positivity) δreal
  cases choice with
  | none =>
    simp only [afterEcho, sub_self, abs_zero]
    exact mul_nonneg loss_nonneg (sq_nonneg _)
  | some b =>
    let next l := MeasuredQueries.branch G ψ (R.offers packet e) l
    let f (mask : Bool) (l : L) :=
      match R.offer l with
      | none => R.finish G packet e (some l) (R.missingOffer l).notice (next l)
      | some inputs => average (pairLaw A D p g h mask (payloadMessages mode b 0 inputs))
        (fun c => R.finish G packet e (some l) (.sent c) (next l))
    change |(∑ l, f false l) - ∑ l, f true l| ≤ loss * ‖ψ‖ ^ 2
    rw [← sum_sub_distrib]
    have localBound (l : L) : |f false l - f true l| ≤ loss * ‖next l‖ ^ 2 := by
      dsimp only [f]
      cases R.offer l with
      | none =>
        rw [sub_self, abs_zero]
        exact mul_nonneg loss_nonneg (sq_nonneg _)
      | some inputs =>
        exact average_close_scaled loss_nonneg (sq_nonneg _)
          (pairLaw_close A D p g h (payloadMessages mode b 0 inputs) hδ hide)
          _ (fun c => R.finish_bounds G packet e (some l) (.sent c) (next l))
    calc
      _ ≤ ∑ l, |f false l - f true l| := abs_sum_le_sum_abs _ _
      _ ≤ ∑ l, loss * ‖next l‖ ^ 2 := sum_le_sum fun l _ => localBound l
      _ = _ := by rw [← mul_sum, MeasuredQueries.branch_total]

/-- Equal decisions and equal visible payloads give exactly the same subsequent
experiment. The measured offer is shared, including when the sender never offers. -/
theorem afterEcho_middle_agrees (A : Setup q N n) (D : ZMod q) (p : Real.Branches (Key q N))
    (h : Bool) (G : Address q N Q → BitVec width) (packet : Packet q n m g Proof)
    (e : E) (ψ : Wires q N Q Z width) (visible hidden : Bits m)
    (good : ¬ hiddenEvent visible (R.echo e) hidden) :
    R.afterEcho A D p .split h true G packet e
        (echoChoice .split h visible hidden (R.echo e)) ψ =
      R.afterEcho A D p .common h true G packet e
        (echoChoice .common h visible hidden (R.echo e)) ψ := by
  rw [echoChoice_agrees _ _ _ _ good]
  cases eq : R.echo e with
  | none => rfl
  | some x =>
    by_cases matchVisible : x = visible
    · simp only [echoChoice, matchVisible, ↓reduceIte, afterEcho]
      apply sum_congr rfl
      intro l _
      cases R.offer l with
      | none => rfl
      | some inputs =>
        dsimp only
        rw [masked_payLaw A D p g h inputs]
    · simp [echoChoice, matchVisible, afterEcho]

end Replay

section Game

variable [DecidableEq Q]
variable (R : EchoReplay q N n m ℓ g width Q Z E L T Proof)
  (S : ProofInterface.Scheme Q V (Statement q N n m g) (Bits m × Real.Branches (Coins N m g))
    Proof PC SC)
  (encodeMR : Key q N ↪ BitVec width) (encodeProof : V ↪ BitVec width)

@[expose] def challengeMessages (mode : Mode) (h : Bool) (visible hidden : Bits m) :
    Real.Branches (Bits m) :=
  match mode with
  | .common => fun _ => visible
  | .split => branchValue h visible hidden

private theorem masked_challengeLaw (A : Setup q N n) (D : ZMod q) (p : Real.Branches (Key q N))
    (h : Bool) (visible hidden : Bits m) :
    pairLaw A D p g h true (challengeMessages .split h visible hidden) =
      pairLaw A D p g h true (fun _ => visible) := by
  unfold pairLaw
  congr 1
  funext b
  cases h <;> cases b <;> rfl

variable (A : Setup q N n) (D : ZMod q) (H : ProofInterface.Tables (Key q N) Q V)
  (addresses : Real.Branches (Key q N)) (h : Bool) (ψ : Wires q N Q Z width)

/-- This is the exact flight-two proof switch input. The proof simulator gets the
received addresses, the keys reconstructed from the shared MR19 table, and the actual
ciphertexts. It gets neither the mode nor the analysis branch or challenge witness. -/
@[expose] def simulatePacket (c : Real.Branches (Cipher q n m g)) (tape : SC) :
    Packet q n m g Proof × ProofInterface.Tables (Key q N) Q V :=
  let p := ReceiverPrefix.reconstructedKeys H.1 addresses
  let (π, G) := ProofInterface.simulateOn S H (addresses, p, c) tape
  ((c, π), G)

@[expose] noncomputable def afterPacket (mode : Mode) (maskPayload : Bool)
    (visible hidden : Bits m) (c : Real.Branches (Cipher q n m g)) (tape : SC) : ℝ :=
  let (packet, current) := simulatePacket S H addresses c tape
  let G := current.encode encodeMR encodeProof
  let p := ReceiverPrefix.reconstructedKeys H.1 addresses
  ∑ e, let next := MeasuredQueries.branch G ψ (R.echoes packet) e
    R.afterEcho A D p mode h maskPayload G packet e
      (echoChoice mode h visible hidden (R.echo e)) next

theorem afterPacket_bounds (mode : Mode) (maskPayload : Bool)
    (visible hidden : Bits m) (c : Real.Branches (Cipher q n m g)) (tape : SC) :
    0 ≤ afterPacket R S encodeMR encodeProof A D H addresses h ψ mode maskPayload visible hidden c tape ∧
      afterPacket R S encodeMR encodeProof A D H addresses h ψ mode maskPayload visible hidden c tape ≤
        ‖ψ‖ ^ 2 := by
  let sent := simulatePacket S H addresses c tape
  let G := sent.2.encode encodeMR encodeProof
  let next e := MeasuredQueries.branch G ψ (R.echoes sent.1) e
  let p := ReceiverPrefix.reconstructedKeys H.1 addresses
  have bounds e := R.afterEcho_bounds A D p mode h maskPayload G sent.1 e
    (echoChoice mode h visible hidden (R.echo e)) (next e)
  exact ⟨sum_nonneg (fun e _ => (bounds e).1),
    (sum_le_sum fun e _ => (bounds e).2).trans_eq (MeasuredQueries.branch_total _ G ψ)⟩

theorem afterPacket_payload_gap (mode : Mode) (visible hidden : Bits m)
    (c : Real.Branches (Cipher q n m g)) (tape : SC) {δ : ℚ} (hδ : 0 ≤ δ)
    (hide : Hiding A (ReceiverPrefix.reconstructedKeys H.1 addresses h) δ) :
    |afterPacket R S encodeMR encodeProof A D H addresses h ψ mode false visible hidden c tape -
        afterPacket R S encodeMR encodeProof A D H addresses h ψ mode true visible hidden c tape| ≤
      ((PackedRegev.Columns ℓ g : ℝ) * (δ : ℝ)) * ‖ψ‖ ^ 2 := by
  let sent := simulatePacket S H addresses c tape
  let G := sent.2.encode encodeMR encodeProof
  let next e := MeasuredQueries.branch G ψ (R.echoes sent.1) e
  let p := ReceiverPrefix.reconstructedKeys H.1 addresses
  let f mask e := R.afterEcho A D p mode h mask G sent.1 e
    (echoChoice mode h visible hidden (R.echo e)) (next e)
  let loss := (PackedRegev.Columns ℓ g : ℝ) * (δ : ℝ)
  change |(∑ e, f false e) - ∑ e, f true e| ≤ loss * ‖ψ‖ ^ 2
  rw [← sum_sub_distrib]
  calc
    _ ≤ ∑ e, |f false e - f true e| := abs_sum_le_sum_abs _ _
    _ ≤ ∑ e, loss * ‖next e‖ ^ 2 := sum_le_sum fun e _ =>
      R.afterEcho_mask_gap A D p mode h G sent.1 e _ (next e) hδ hide
    _ = _ := by rw [← mul_sum, MeasuredQueries.branch_total]

private theorem common_packet_relabel (h' : Bool) (visible hidden : Bits m)
    (c : Real.Branches (Cipher q n m g)) (tape : SC) :
    afterPacket R S encodeMR encodeProof A D H addresses h ψ .common false visible hidden c tape =
      afterPacket R S encodeMR encodeProof A D H addresses h' ψ .common false visible hidden c tape := by
  unfold afterPacket
  dsimp only
  apply sum_congr rfl
  intro e _
  cases R.echo e with
  | none => rfl
  | some x =>
    by_cases hit : x = visible
    · simp only [echoChoice, hit, ↓reduceIte, Replay.afterEcho,
        payloadMessages, pairLaw_unmasked]
    · simp only [echoChoice, hit, ↓reduceIte, Replay.afterEcho]

private theorem split_packet_relabel (h' : Bool) (visible hidden visible' hidden' : Bits m)
    (same : branchValue h visible hidden = branchValue h' visible' hidden')
    (c : Real.Branches (Cipher q n m g)) (tape : SC) :
    afterPacket R S encodeMR encodeProof A D H addresses h ψ .split false visible hidden c tape =
      afterPacket R S encodeMR encodeProof A D H addresses h' ψ .split false visible' hidden' c tape := by
  unfold afterPacket
  dsimp only
  apply sum_congr rfl
  intro e _
  have decision :
      echoChoice .split h visible hidden (R.echo e) =
        echoChoice .split h' visible' hidden' (R.echo e) := by
    cases R.echo e with
    | none => rfl
    | some x => simp only [echoChoice, same]
  rw [decision]
  cases echoChoice .split h' visible' hidden' (R.echo e) with
  | none => rfl
  | some b => simp only [Replay.afterEcho, pairLaw_unmasked]

variable [Fintype SC]

/-- Acceptance from a fixed first-flight history. Independent uniform draws represent
the common challenge and the hidden challenge. At the split endpoint, these are the
two independent branch challenges, merely relabeled by `branchValuesEquiv`. -/
@[expose] noncomputable def run (mode : Mode) (maskChallenge maskPayload : Bool) : ℝ :=
  let p := ReceiverPrefix.reconstructedKeys H.1 addresses
  average (uniformOfFintype (Bits m)) fun visible =>
    average (uniformOfFintype (Bits m)) fun hidden =>
      average (pairLaw A D p g h maskChallenge (challengeMessages mode h visible hidden)) fun c =>
        average S.simTape fun tape =>
          afterPacket R S encodeMR encodeProof A D H addresses h ψ mode maskPayload visible hidden c tape

/-- The common endpoint does not use the analysis branch. -/
theorem run_common_relabel (h' : Bool) :
    run R S encodeMR encodeProof A D H addresses h ψ .common false false =
      run R S encodeMR encodeProof A D H addresses h' ψ .common false false := by
  unfold run
  simp only [challengeMessages, pairLaw_unmasked, common_packet_relabel R S encodeMR encodeProof A D H addresses h ψ h']

/-- The split endpoint does not use the analysis branch. Relabeling the two
independent challenge draws gives identical ciphertexts and echo decisions. -/
theorem run_split_relabel :
    run R S encodeMR encodeProof A D H addresses false ψ .split false false =
      run R S encodeMR encodeProof A D H addresses true ψ .split false false := by
  unfold run
  conv_rhs => rw [average_comm (uniformOfFintype (Bits m)) (uniformOfFintype (Bits m))]
  apply congrArg (average (uniformOfFintype (Bits m)))
  funext visible
  apply congrArg (average (uniformOfFintype (Bits m)))
  funext hidden
  have same : branchValue false visible hidden = branchValue true hidden visible := by
    funext b
    cases b <;> rfl
  simp only [challengeMessages, pairLaw_unmasked,
    split_packet_relabel R S encodeMR encodeProof A D H addresses false ψ true visible hidden hidden visible same,
    same]

theorem run_bounds (mode : Mode) (maskChallenge maskPayload : Bool) :
    0 ≤ run R S encodeMR encodeProof A D H addresses h ψ mode maskChallenge maskPayload ∧
      run R S encodeMR encodeProof A D H addresses h ψ mode maskChallenge maskPayload ≤ ‖ψ‖ ^ 2 :=
  average_bounds _ _ fun visible => average_bounds _ _ fun hidden =>
    average_bounds _ _ fun c => average_bounds _ _ fun tape =>
      afterPacket_bounds R S encodeMR encodeProof A D H addresses h ψ mode maskPayload visible hidden c tape

theorem run_challenge_gap (mode : Mode) (maskPayload : Bool)
    {δ : ℚ} (hδ : 0 ≤ δ)
    (hide : Hiding A (ReceiverPrefix.reconstructedKeys H.1 addresses h) δ) :
    |run R S encodeMR encodeProof A D H addresses h ψ mode false maskPayload -
        run R S encodeMR encodeProof A D H addresses h ψ mode true maskPayload| ≤
      ((PackedRegev.Columns m g : ℝ) * (δ : ℝ)) * ‖ψ‖ ^ 2 := by
  have δreal : 0 ≤ (δ : ℝ) := by exact_mod_cast hδ
  unfold run
  apply ProofInterface.average_gap_le
  intro visible
  apply ProofInterface.average_gap_le
  intro hidden
  exact average_close_scaled (mul_nonneg (by positivity) δreal) (sq_nonneg _)
    (pairLaw_close A D _ g h (challengeMessages mode h visible hidden) hδ hide) _
    (fun c => average_bounds _ _ fun tape =>
      afterPacket_bounds R S encodeMR encodeProof A D H addresses h ψ mode maskPayload visible hidden c tape)

theorem run_payload_gap (mode : Mode) (maskChallenge : Bool)
    {δ : ℚ} (hδ : 0 ≤ δ)
    (hide : Hiding A (ReceiverPrefix.reconstructedKeys H.1 addresses h) δ) :
    |run R S encodeMR encodeProof A D H addresses h ψ mode maskChallenge false -
        run R S encodeMR encodeProof A D H addresses h ψ mode maskChallenge true| ≤
      ((PackedRegev.Columns ℓ g : ℝ) * (δ : ℝ)) * ‖ψ‖ ^ 2 := by
  unfold run
  repeat' apply ProofInterface.average_gap_le; intro _
  exact afterPacket_payload_gap R S encodeMR encodeProof A D H addresses h ψ mode _ _ _ _ hδ hide

/-- Draw the hidden challenge after the measured echo in the masked game. The proof and
echo are functions of the visible ciphertext and the current table, never of the hidden draw. -/
private noncomputable def middle (mode : Mode) : ℝ :=
  let p := ReceiverPrefix.reconstructedKeys H.1 addresses
  average (uniformOfFintype (Bits m)) fun visible =>
    average (pairLaw A D p g h true (fun _ => visible)) fun c =>
      average S.simTape fun tape =>
        let (packet, current) := simulatePacket S H addresses c tape
        let G := current.encode encodeMR encodeProof
        ∑ e, let next := MeasuredQueries.branch G ψ (R.echoes packet) e
          average (uniformOfFintype (Bits m)) fun hidden =>
            R.afterEcho A D p mode h true G packet e
              (echoChoice mode h visible hidden (R.echo e)) next

private theorem run_middle (mode : Mode) :
    run R S encodeMR encodeProof A D H addresses h ψ mode true true =
      middle R S encodeMR encodeProof A D H addresses h ψ mode := by
  let p := ReceiverPrefix.reconstructedKeys H.1 addresses
  unfold run middle
  apply congrArg (average (uniformOfFintype (Bits m)))
  funext visible
  have law (hidden : Bits m) :
      pairLaw A D p g h true (challengeMessages mode h visible hidden) =
        pairLaw A D p g h true (fun _ => visible) := by
    cases mode
    · rfl
    · exact masked_challengeLaw A D p h visible hidden
  change average (uniformOfFintype (Bits m)) (fun hidden =>
      average (pairLaw A D p g h true (challengeMessages mode h visible hidden)) (fun c =>
        average S.simTape (fun tape =>
          afterPacket R S encodeMR encodeProof A D H addresses h ψ mode true visible hidden c tape))) = _
  simp_rw [law]
  rw [average_comm (uniformOfFintype (Bits m)) (pairLaw A D p g h true (fun _ => visible))]
  apply congrArg (average (pairLaw A D p g h true (fun _ => visible)))
  funext c
  rw [average_comm (uniformOfFintype (Bits m)) S.simTape]
  apply congrArg (average S.simTape)
  funext tape
  unfold afterPacket
  exact average_sum (uniformOfFintype (Bits m)) _

theorem run_middle_gap :
    |run R S encodeMR encodeProof A D H addresses h ψ .common true true -
        run R S encodeMR encodeProof A D H addresses h ψ .split true true| ≤
      2 / (2 : ℝ) ^ m * ‖ψ‖ ^ 2 := by
  rw [run_middle, run_middle]
  unfold middle
  apply ProofInterface.average_gap_le
  intro visible
  apply ProofInterface.average_gap_le
  intro c
  apply ProofInterface.average_gap_le
  intro tape
  let sent := simulatePacket S H addresses c tape
  let G := sent.2.encode encodeMR encodeProof
  let next e := MeasuredQueries.branch G ψ (R.echoes sent.1) e
  let p := ReceiverPrefix.reconstructedKeys H.1 addresses
  let f mode (e : E) (hidden : Bits m) :=
    R.afterEcho A D p mode h true G sent.1 e (echoChoice mode h visible hidden (R.echo e)) (next e)
  let F mode (e : E) := average (uniformOfFintype (Bits m)) (f mode e)
  change |(∑ e, F .common e) - ∑ e, F .split e| ≤ 2 / (2 : ℝ) ^ m * ‖ψ‖ ^ 2
  rw [← sum_sub_distrib]
  calc
    _ ≤ ∑ e, |F .common e - F .split e| := abs_sum_le_sum_abs _ _
    _ ≤ ∑ e, 2 / (2 : ℝ) ^ m * ‖next e‖ ^ 2 := by
      apply sum_le_sum
      intro e _
      apply hiddenEcho_gap visible (R.echo e) (‖next e‖ ^ 2) (f .common e) (f .split e)
      · intro hidden
        obtain ⟨c₀, c₁⟩ := R.afterEcho_bounds A D p .common h true G sent.1 e
          (echoChoice .common h visible hidden (R.echo e)) (next e)
        obtain ⟨s₀, s₁⟩ := R.afterEcho_bounds A D p .split h true G sent.1 e
          (echoChoice .split h visible hidden (R.echo e)) (next e)
        exact ⟨c₀, c₁, s₀, s₁⟩
      · intro hidden good
        exact (R.afterEcho_middle_agrees A D p h G sent.1 e (next e) visible hidden good).symm
    _ = _ := by rw [← mul_sum, MeasuredQueries.branch_total]

/-- One good first-flight history pays for masking and restoring both ciphertext widths,
plus the two exceptional hidden strings. The incoming branch need not be normalized. -/
theorem run_gap {δ : ℚ} (hδ : 0 ≤ δ)
    (hide : Hiding A (ReceiverPrefix.reconstructedKeys H.1 addresses h) δ) :
    |run R S encodeMR encodeProof A D H addresses h ψ .common false false -
        run R S encodeMR encodeProof A D H addresses h ψ .split false false| ≤
      (2 * ((PackedRegev.Columns m g : ℝ) + PackedRegev.Columns ℓ g) * (δ : ℝ)
        + 2 / (2 : ℝ) ^ m) * ‖ψ‖ ^ 2 := by
  let score := run R S encodeMR encodeProof A D H addresses h ψ
  let a := score .common false false
  let b := score .common true false
  let c := score .common true true
  let d := score .split true true
  let e := score .split false true
  let f := score .split false false
  have hab := run_challenge_gap R S encodeMR encodeProof A D H addresses h ψ .common false hδ hide
  have hbc := run_payload_gap R S encodeMR encodeProof A D H addresses h ψ .common true hδ hide
  have hcd := run_middle_gap R S encodeMR encodeProof A D H addresses h ψ
  have hde := run_challenge_gap R S encodeMR encodeProof A D H addresses h ψ .split true hδ hide
  have hef := run_payload_gap R S encodeMR encodeProof A D H addresses h ψ .split false hδ hide
  change |a - b| ≤ _ at hab
  change |b - c| ≤ _ at hbc
  change |c - d| ≤ _ at hcd
  change |e - d| ≤ _ at hde
  change |f - e| ≤ _ at hef
  rw [abs_sub_comm e d] at hde
  rw [abs_sub_comm f e] at hef
  change |a - f| ≤ _
  linarith only [hab, hbc, hcd, hde, hef, abs_sub_le a b f, abs_sub_le b c f,
    abs_sub_le c d f, abs_sub_le d e f]

end Game

section FirstFlight

variable {M U : Type} [Fintype M] [Fintype U] [DecidableEq Q] [Fintype SC]
variable (S : ProofInterface.Scheme Q V (Statement q N n m g)
    (Bits m × Real.Branches (Coins N m g)) Proof PC SC)
  (pre : ProofInterface.Prefix (Key q N) Q V Z M width)
  (first : M → ReceiverPrefix.FirstFlight q N)
  (replay : M → EchoReplay q N n m ℓ g width Q Z E L T Proof)
  (noSecond : ProofInterface.Continuation (Key q N) Q Z M U (Statement q N n m g) Proof width)
  (A : Setup q N n) (D : ZMod q) (H : ProofInterface.Tables (Key q N) Q V) (δ : ℚ)

/-- Both endpoints continue after a missing or rejected first flight and make no proof
write on those branches. A usable first flight selects the hiding branch for the analysis.
When there is no hiding branch, the comparison charges that entire history. -/
@[expose] noncomputable def historyScore (mode : Mode) (history : M) : ℝ :=
  let ψ := pre.branch H history
  let decline := noSecond.accept (H.encode pre.mr pre.proof) history none ψ
  match first history with
  | none => decline
  | some addresses =>
    if addresses false = addresses true then decline else
      let p := ReceiverPrefix.reconstructedKeys H.1 addresses
      let h := (hidingBranch A p δ).getD false
      run (replay history) S pre.mr pre.proof A D H addresses h ψ mode false false

@[expose] noncomputable def firstScore (mode : Mode) : ℝ :=
  ∑ history, historyScore S pre first replay noSecond A D H δ mode history

/-- The same two-exceptional-key event as in `ReceiverPrefix`, now weighted by
the joint prefix that retains both oracle domains and the caller's workspace. -/
@[expose] noncomputable def badMass : ℝ :=
  ∑ history, if ReceiverPrefix.badFlight A H.1 δ (first history) then ‖pre.branch H history‖ ^ 2 else 0

@[expose] noncomputable def switchCost (m ℓ g : ℕ) (δ : ℚ) : ℝ :=
  2 * ((PackedRegev.Columns m g : ℝ) + PackedRegev.Columns ℓ g) * (δ : ℝ) + 2 / (2 : ℝ) ^ m

/-- This comparison begins after the true-statement zero-knowledge switch. A malformed
or colliding first flight follows the same continuation. An issued first flight with two
exceptional keys can cost at most its incoming branch weight. -/
theorem firstScore_gap (hδ : 0 ≤ δ) :
    |firstScore S pre first replay noSecond A D H δ .common -
      firstScore S pre first replay noSecond A D H δ .split| ≤
        badMass pre first A H δ + switchCost m ℓ g δ := by
  let f mode := historyScore S pre first replay noSecond A D H δ mode
  let mass history := ‖pre.branch H history‖ ^ 2
  let bad history := if ReceiverPrefix.badFlight A H.1 δ (first history) then mass history else 0
  let cost := switchCost m ℓ g δ
  have nonneg : 0 ≤ cost := by
    have : 0 ≤ (δ : ℝ) := by exact_mod_cast hδ
    unfold cost switchCost
    positivity
  have per (history : M) :
      |f .common history - f .split history| ≤ bad history + cost * mass history := by
    have base : 0 ≤ cost * mass history := mul_nonneg nonneg (sq_nonneg _)
    cases packet : first history with
    | none =>
      simpa [f, bad, historyScore, packet, ReceiverPrefix.badFlight] using base
    | some addresses =>
      let p := ReceiverPrefix.reconstructedKeys H.1 addresses
      by_cases equal : addresses false = addresses true
      · simpa [f, bad, historyScore, packet, ReceiverPrefix.badFlight, equal] using base
      · cases selected : hidingBranch A p δ with
        | none =>
          have failed := (hidingBranch_none A p δ).mp selected
          have event : ReceiverPrefix.badFlight A H.1 δ (some addresses) := ⟨equal, failed⟩
          let localScore mode := run (replay history) S pre.mr pre.proof A D H addresses false
            (pre.branch H history) mode false false
          have c := run_bounds (replay history) S pre.mr pre.proof A D H addresses false
            (pre.branch H history) .common false false
          have s := run_bounds (replay history) S pre.mr pre.proof A D H addresses false
            (pre.branch H history) .split false false
          have diff : |localScore .common - localScore .split| ≤ mass history :=
            abs_le.mpr ⟨by linarith [c.1, s.2], by linarith [c.2, s.1]⟩
          simpa [f, bad, historyScore, packet, equal, p, selected, event, localScore] using
            diff.trans (le_add_of_nonneg_right base)
        | some h =>
          have valid := hidingBranch_valid A p δ h selected
          have event : ¬ ReceiverPrefix.badFlight A H.1 δ (some addresses) :=
            fun failure => failure.2 h valid
          have bound := run_gap (replay history) S pre.mr pre.proof A D H addresses h
            (pre.branch H history) hδ valid
          simpa [f, bad, historyScore, packet, equal, p, selected, event, cost, switchCost, mass]
            using bound
  change |(∑ history, f .common history) - ∑ history, f .split history| ≤ (∑ history, bad history) + cost
  rw [← sum_sub_distrib]
  calc
    _ ≤ ∑ history, |f .common history - f .split history| := abs_sum_le_sum_abs _ _
    _ ≤ ∑ history, (bad history + cost * mass history) := sum_le_sum fun history _ => per history
    _ = _ := by rw [sum_add_distrib, ← mul_sum, pre.branch_total H, mul_one]

end FirstFlight

section SampledFirstFlight

variable {M U : Type} [Fintype M] [Fintype U] [DecidableEq Q] [Fintype SC] [Fintype V] [Nonempty V]
variable (schemeFor : Setup q N n → ProofInterface.Scheme Q V (Statement q N n m g)
    (Bits m × Real.Branches (Coins N m g)) Proof PC SC)
  (preFor : Setup q N n → ProofInterface.Prefix (Key q N) Q V Z M width)
  (firstFor : Setup q N n → M → ReceiverPrefix.FirstFlight q N)
  (replayFor : Setup q N n → M → EchoReplay q N n m ℓ g width Q Z E L T Proof)
  (noSecondFor : Setup q N n →
    ProofInterface.Continuation (Key q N) Q Z M U (Statement q N n m g) Proof width)
  (D : ZMod q) (δ : ℚ)

@[expose] noncomputable def jointBadProbability : ℝ :=
  𝔼 A : Setup q N n, 𝔼 H : ProofInterface.Tables (Key q N) Q V,
    badMass (preFor A) (firstFor A) A H δ

omit [Nonempty V] in
/-- The proof table may be fixed before applying a bound to the MR19 prefix. -/
theorem jointBadProbability_fixedProof :
    jointBadProbability preFor firstFor δ =
      𝔼 proofTable : Q → V, 𝔼 A : Setup q N n, 𝔼 mrTable : ReceiverPrefix.Table q N,
        badMass (preFor A) (firstFor A) A (mrTable, proofTable) δ := by
  let f (A : Setup q N n) (H : ProofInterface.Tables (Key q N) Q V) :=
    badMass (preFor A) (firstFor A) A H δ
  have per (A : Setup q N n) :
      (𝔼 H : ProofInterface.Tables (Key q N) Q V, f A H) =
        𝔼 proofTable : Q → V, 𝔼 mrTable : ReceiverPrefix.Table q N, f A (mrTable, proofTable) := by
    rw [← univ_product_univ, expect_product, expect_comm]
  unfold jointBadProbability
  change (𝔼 A, 𝔼 H, f A H) = 𝔼 proofTable, 𝔼 A, 𝔼 mrTable, f A (mrTable, proofTable)
  simp_rw [per]
  rw [expect_comm]

@[expose] noncomputable def acceptScore (mode : Mode) : ℝ :=
  𝔼 A : Setup q N n, 𝔼 H : ProofInterface.Tables (Key q N) Q V,
    firstScore (schemeFor A) (preFor A) (firstFor A) (replayFor A) (noSecondFor A) A D H δ mode

private theorem expect_gap {X : Type} [Fintype X] (f g cost : X → ℝ)
    (h : ∀ x, |f x - g x| ≤ cost x) : |(𝔼 x, f x) - 𝔼 x, g x| ≤ 𝔼 x, cost x := by
  rw [← expect_sub_distrib]
  exact (abs_expect_le _ _).trans (expect_le_expect fun x _ => h x)

/-- Averaging over independent public setup and both random-oracle domains preserves
the masked-ciphertext and hidden-echo bounds. The bad probability is left explicit for
the two-address theorem. -/
theorem acceptScore_gap (hδ : 0 ≤ δ) :
    |acceptScore schemeFor preFor firstFor replayFor noSecondFor D δ .common -
      acceptScore schemeFor preFor firstFor replayFor noSecondFor D δ .split| ≤
        jointBadProbability preFor firstFor δ + switchCost m ℓ g δ := by
  let cost := switchCost m ℓ g δ
  let bad (A : Setup q N n) (H : ProofInterface.Tables (Key q N) Q V) :=
    badMass (preFor A) (firstFor A) A H δ
  let score mode (A : Setup q N n) (H : ProofInterface.Tables (Key q N) Q V) :=
    firstScore (schemeFor A) (preFor A) (firstFor A) (replayFor A) (noSecondFor A) A D H δ mode
  change |(𝔼 A, 𝔼 H, score .common A H) - 𝔼 A, 𝔼 H, score .split A H| ≤ (𝔼 A, 𝔼 H, bad A H) + cost
  calc
    _ ≤ 𝔼 A, 𝔼 H, (bad A H + cost) := by
      apply expect_gap
      intro A
      apply expect_gap
      intro H
      exact firstScore_gap (schemeFor A) (preFor A) (firstFor A) (replayFor A) (noSecondFor A) A D H δ hδ
    _ = _ := by simp only [expect_add_distrib, Fintype.expect_const]

end SampledFirstFlight

section HonestProof

abbrev PackedWitness (N m g : ℕ) := Bits m × Real.Branches (Coins N m g)

/-- The packed common-challenge relation on the exact transmitted ciphertexts. -/
@[expose] def packedRelation (A : Setup q N n) (D : ZMod q)
    (I : Statement q N n m g) (w : PackedWitness N m g) : Prop :=
  ∀ b, I.2.2 b = PackedRegev.encrypt A D (I.2.1 b) g w.1 (w.2 b)

/-- The trusted honest sender uses one common challenge and independent binary matrices. -/
@[expose] def honestProofRequest (A : Setup q N n) (D : ZMod q)
    (t p : Real.Branches (Key q N)) (w : PackedWitness N m g) :
    ProofInterface.TrueRequest (packedRelation A D : Statement q N n m g → _) :=
  ⟨((t, p, fun b => PackedRegev.encrypt A D (p b) g w.1 (w.2 b)), w), fun _ => rfl⟩

variable {M U : Type} [Fintype M] [Fintype U] [DecidableEq Q] [Fintype V]
variable [Fintype PC] [Fintype SC]
variable (S : ProofInterface.Scheme Q V (Statement q N n m g) (PackedWitness N m g) Proof PC SC)
  (pre : ProofInterface.Prefix (Key q N) Q V Z M width)
  (first : M → ReceiverPrefix.FirstFlight q N) (keys : M → Real.Branches (Key q N))
  (after : PackedWitness N m g →
    ProofInterface.Continuation (Key q N) Q Z M U (Statement q N n m g) Proof width)
  (A : Setup q N n) (D : ZMod q)

/-- The prefix records the keys computed on this history before the proof call.
An absent first flight or repeated addresses does not issue a proof. The honest tape
can remain in the trusted part of the continuation for the later echo check. -/
@[expose] def proofTest (w : PackedWitness N m g) :
    ProofInterface.ZeroKnowledgeTest (Key q N) Q V (Statement q N n m g)
      (PackedWitness N m g) Proof Z M U width (packedRelation A D) where
  pre := pre
  select history := do
    let t ← first history
    if t false = t true then none else some (honestProofRequest A D t (keys history) w)
  tail := after w

/-- Average the actual proof-replacement experiment over the independent honest
challenge and both independent encryption coin matrices. The proof path, including
its updates, is the only changing operation on the shared prefix and continuation. -/
@[expose] noncomputable def proofAccept (simulate : Bool) : ℝ :=
  average (uniformOfFintype (PackedWitness N m g)) fun w =>
    let test := proofTest pre first keys after A D w
    if simulate then ProofInterface.Experiment.simulatedZK S test.pre test.select test.tail
    else ProofInterface.Experiment.realZK S test.pre test.select test.tail

/-- The generic proof bound applies to this concrete true packed statement. The
admissibility premise is on the full chosen test, including the live continuation.
The native lowering must identify the reconstructed keys on retained histories. -/
theorem true_proof_gap
    (tests : ProofInterface.Admissible (Key q N) Q V (Statement q N n m g)
      (PackedWitness N m g) Proof width (packedRelation A D)) {εcmp εsnd εzk : ℝ}
    (secure : ProofInterface.Satisfies (packedRelation A D) S tests εcmp εsnd εzk)
    (admitted : ∀ w, tests.zeroKnowledge (proofTest pre first keys after A D w)) :
    |proofAccept S pre first keys after A D false - proofAccept S pre first keys after A D true| ≤ εzk := by
  unfold proofAccept
  apply ProofInterface.average_gap_le
  intro w
  exact secure.zeroKnowledge (proofTest pre first keys after A D w) (admitted w)

end HonestProof

end Replay

end EchoOT.ReceiverSwitch
