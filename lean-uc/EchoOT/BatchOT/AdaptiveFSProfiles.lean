module

public import EchoOT.BatchOT.AdaptiveFSCount
public import EchoOT.BatchOT.FiatShamirProtocol
public import EchoOT.BatchOT.Sender.Proofs.BadWeightProbs
public import EchoOT.BatchOTq.Final.Batch169.Hyps

/-! # The adaptive structural experiment in the two wire profiles

The seed coordinates of the main random oracle are a product factor. The two decryption
keys used here are the keys in the switched corrupt-sender experiment.
-/

@[expose] public noncomputable section
namespace EchoOT.BatchOT.FS

open CorruptSender CorruptSender.Proofs Field64

abbrev NativeSlices (P : Params) := P.Seed →
  P.TweakVal × P.CheckVal × (P.Salt → P.Check → ZMod 2 → P.L → ZMod 2)

abbrev OtherTables (P : Params) := (P.In .setupRow → P.RowPub) × (Unit → P.SharedPub) ×
  (P.In .addrH → P.Pad) × (P.In .addrF → P.Key) × (P.In .out → P.M)

/-- A coordinate permutation; in particular the salt does not select the tweak or grid. -/
def splitMain (P : Params) : P.Table ≃ NativeSlices P × OtherTables P where
  toFun T := (fun r => (T.tweakExp r, T.checkExp r, fun s => T.bit s r),
    (fun i => T ⟨.setupRow,i⟩), (fun u => T ⟨.setupShared,u⟩),
    (fun a => T ⟨.addrH,a⟩), (fun a => T ⟨.addrF,a⟩), fun a => T ⟨.out,a⟩)
  invFun t
    | ⟨.tweakExp, r⟩ => (t.1 r).1
    | ⟨.checkExp, r⟩ => (t.1 r).2.1
    | ⟨.bit, (s,r,j,v,x)⟩ => (t.1 r).2.2 s j v x
    | ⟨.setupRow, i⟩ => t.2.1 i
    | ⟨.setupShared, u⟩ => t.2.2.1 u
    | ⟨.addrH, a⟩ => t.2.2.2.1 a
    | ⟨.addrF, a⟩ => t.2.2.2.2.1 a
    | ⟨.out, a⟩ => t.2.2.2.2.2 a
  left_inv T := by funext ⟨d,x⟩; cases d <;> rfl
  right_inv t := rfl

def decodeSlices : NativeSlices reference ≃ SeedTable :=
  Equiv.piCongrRight fun _ => Instance.tweakEquiv.prodCongr
    ((Equiv.piCongrRight fun _ => ofBits.toEquiv).prodCongr (Equiv.refl _))

/-- Independent uniform auxiliary tables for the reference ciphertext modulus. -/
def referenceAux : reference.Table ≃ SeedTable × OtherTables reference :=
  (splitMain reference).trans (decodeSlices.prodCongr (Equiv.refl _))

/-- Independent uniform auxiliary tables for the compact ciphertext modulus. -/
def compactAux : compact.Table ≃ SeedTable × OtherTables compact :=
  (splitMain compact).trans (decodeSlices.prodCongr (Equiv.refl _))

/-- Base labels depend only on the shared encryption parameters, provisioned branch
keys and the submitted packet. -/
def rawLabels {P : Params} (shared : P.SharedPub) (k : P.Row → ZMod 2 → P.KeyCoins)
    (L : P.Packet) (i : P.Row) (b : ZMod 2) : P.L :=
  P.dec shared (P.secret (k i b)) (L.2.2.2 i) b (P.offset L.2.1 L.2.2.1 b)

def bodyShape (η : Label) (v : Fin 169 → ZMod 2 → Label) : ParamsForCheck :=
  (η, fun i => v i 0, fun i => v i 1 - v i 0)

open scoped Classical in
theorem eventEq {P : Params} (T : P.Table) (r : P.Seed) (L : P.Packet)
    (k : P.Row → ZMod 2 → P.KeyCoins) :
    let V := T.viewAt L.1 r
    let C := fun i => rawLabels T.shared k L i 0
    let D := fun i => rawLabels T.shared k L i 1 - C i + T.gamma r
    ZeroEv V k L ∨ SepEv V k L ↔ (∃ i, D i = 0) ∨ ∃ b b',
      NeedsSeparation P.π D b b' ∧ ¬Separated P.π (T.columns r) (T.bit L.1 r) C D b b' := by
  dsimp only
  unfold ZeroEv SepEv
  rw [funext (diff_eq_add_tweak (T.viewAt L.1 r) k L)]
  have hz : zeroLabel (T.viewAt L.1 r) k L = fun i => rawLabels T.shared k L i 0 := by
    funext i
    simp only [zeroLabel, branchLabel, zero_smul, add_zero, rawLabels, Params.Table.viewAt]
  rw [hz]
  rfl
theorem referenceEvent (T : reference.Table) (r : Label) (L : reference.Packet)
    (k : reference.Row → ZMod 2 → reference.KeyCoins) :
    ZeroEv (T.viewAt L.1 r) k L ∨ SepEv (T.viewAt L.1 r) k L ↔
      r ∈ badSeeds (bodyShape L.1 (rawLabels T.shared k L)) (referenceAux T).1 := by
  classical
  refine (eventEq T r L k).trans ?_
  rw [badSeeds, Finset.mem_filter, and_iff_right (Finset.mem_univ _)]
  rfl

set_option maxRecDepth 8000 in
theorem compactEvent (T : compact.Table) (r : Label) (L : compact.Packet)
    (k : compact.Row → ZMod 2 → compact.KeyCoins) :
    ZeroEv (T.viewAt L.1 r) k L ∨ SepEv (T.viewAt L.1 r) k L ↔
      r ∈ badSeeds (bodyShape L.1 (rawLabels T.shared k L)) (compactAux T).1 := by
  classical
  refine (eventEq T r L k).trans ?_
  rw [badSeeds, Finset.mem_filter, and_iff_right (Finset.mem_univ _)]
  rfl

open Cslib.Quantum Finset
open scoped BigOperators Classical
attribute [local instance] tagsFintype saltTagsFintype dataFintype labelDecEq

/-- Average over the remaining main-oracle domains after splitting off the uniform
check coordinates. This also allows the sender's strategy to depend on the remaining domains. -/
private theorem liftMean {A S R : Type} [Fintype A] [Fintype S] [Fintype R]
    (e : A ≃ S × R) (f : A → ℝ) {c : ℝ} (hc : 0 ≤ c)
    (h : ∀ r, (𝔼 s : S, f (e.symm (s,r))) ≤ c) : (𝔼 a, f a) ≤ c := by
  rcases isEmpty_or_nonempty A with z | z
  · simpa [Fintype.expect_eq_sum_div_card] using hc
  have : Nonempty R := ⟨(e (Classical.ofNonempty : A)).2⟩
  calc
    _ = 𝔼 sr : S × R, f (e.symm sr) := Fintype.expect_equiv e _ _ fun _ => by simp
    _ = 𝔼 s : S, 𝔼 r : R, f (e.symm (s,r)) := by
      simpa only [univ_product_univ] using expect_product (univ : Finset S) (univ : Finset R) _
    _ = 𝔼 r : R, 𝔼 s : S, f (e.symm (s,r)) := expect_comm ..
    _ ≤ _ := by rw [← Fintype.expect_const (ι := R) c]; exact expect_le_expect fun r _ => h r

/-- Both branch keys and the public first digest may depend on the other oracle tables.
They are fixed before the binding oracle is sampled. The measured selection strategy and
the body it outputs may make coherent queries to that oracle. -/
def PacketSelectionBound (P : Params)
    (I : Type) [Fintype I] [DecidableEq I]
    (X : Type) [Fintype X] [DecidableEq X] [Nonempty X]
    (view : P.Table → (X → X → Label) → I → Label → Prop) : Prop :=
  ∀ {V W B : Type} [Fintype V] [Fintype W] [Fintype B]
    (step : X → (EuclideanSpace ℂ V ≃ₗᵢ[ℂ] EuclideanSpace ℂ V))
    (p : P.Table → (X → X → Label) → MeasuredPrefix I X V W B)
    (ψ : P.Table → (X → X → Label) → ValueState I V W)
    (read : P.Table → (X → X → Label) → B → I)
    (first : P.Table → (X → X → Label) → I → X) (K : ℝ),
    0 ≤ K → (∀ t f, ‖ψ t f‖ = 1) → (∀ t f, (p t f).updateCost ≤ K) →
    (𝔼 T : P.Table, 𝔼 F : X → X → Label, 𝔼 H : I → X, ∑ b,
      let i := read T F b
      if view T F i (F (first T F i) (H i)) then ‖(p T F).state step (ψ T F) H b‖^2 else 0) ≤
      (29348 * (2^145 + 1024) / 2^416 : ℝ) * (K+1)^2 + 1/2^336 + 1/2^292

private theorem selectionFromSplit (P : Params)
    {I X R : Type} [Fintype I] [DecidableEq I] [Fintype X] [DecidableEq X] [Nonempty X] [Fintype R]
    (size : Fintype.card X = 2^416) (e : P.Table ≃ SeedTable × R)
    (shape : P.Table → (X → X → Label) → I → ParamsForCheck)
    (view : P.Table → (X → X → Label) → I → Label → Prop)
    (desc : ∀ t f i r, view t f i r ↔ r ∈ badSeeds (shape t f i) (e t).1) :
    PacketSelectionBound P I X view := by
  intro V W B _ _ _ step p ψ read first K hK unit cost
  apply liftMean e _ (by positivity)
  intro rest
  let get (s : SeedTable) := e.symm (s, rest)
  have j := adaptiveStructural (I := I) size step (fun s => p (get s)) (fun s => ψ (get s))
    (fun s => unit (get s)) (fun s => read (get s)) (fun s => shape (get s)) (fun s => first (get s))
    hK (fun s => cost (get s))
  simpa only [get, desc, Equiv.apply_symm_apply] using j

abbrev PacketKeys (P : Params) :=
  P.Table → (Digest → Digest → Label) → P.Packet → P.Row → ZMod 2 → P.KeyCoins

def switchedEvent {P : Params} (seedOf : Label → P.Seed) (k : PacketKeys P)
    (T : P.Table) (F : Digest → Digest → Label) (L : P.Packet) (r : Label) : Prop :=
  let v := T.viewAt L.1 (seedOf r)
  ZeroEv v (k T F L) L ∨ SepEv v (k T F L) L

local instance (P : Params) : Fintype (OtherTables P) := by
  classical
  unfold OtherTables
  infer_instance
private theorem cardDigest : Fintype.card Digest = 2^416 := by
  rw [Fintype.card_congr (BitVec.equivFin.toEquiv : BitVec 416 ≃ Fin (2^416)), Fintype.card_fin]
/-- Adaptive structural failure under the reference MLWE wire format, averaged over its
actual main table, challenge table, and binding table, before the correction. -/
theorem referenceSelection (k : PacketKeys reference) :
    PacketSelectionBound reference reference.Packet Digest (switchedEvent (fun r => r) k) := by
  let e := referenceAux
  exact @selectionFromSplit reference reference.Packet Digest (OtherTables reference) _ _ _ _ _ _ cardDigest e
    (fun T F L => bodyShape L.1 (rawLabels T.shared (k T F L) L)) (switchedEvent (P := reference) (fun r => r) k)
    (fun T F L r => referenceEvent T r L (k T F L))

/-- The same experiment and bound for compact MLWE ciphertexts. -/
theorem compactSelection (k : PacketKeys compact) :
    PacketSelectionBound compact compact.Packet Digest (switchedEvent (fun r => r) k) := by
  let e := compactAux
  exact @selectionFromSplit compact compact.Packet Digest (OtherTables compact) _ _ _ _ _ _ cardDigest e
    (fun T F L => bodyShape L.1 (rawLabels T.shared (k T F L) L)) (switchedEvent (P := compact) (fun r => r) k)
    (fun T F L r => compactEvent T r L (k T F L))

/-- Soundness data for the 3,200-check grid. The encryption and output maps agree
with the reference six-round profile. -/
def referenceSound : reference.Sound where
  pi_surjective := Profile.pi0_surjective
  pad_two := Instance.batch169Sound _ DecBound.decBound_batch169 |>.pad_two
  tweakEquiv := Instance.tweakEquiv
  tweak_eq := fun _ => rfl
  F := F64
  checkFieldDecEq := Instance.decEqF64
  k := 3
  m := 3200
  checkEquiv := Equiv.refl _
  pack := pack169
  pack_injective := pack169_injective
  points := FS.point
  points_injective := FS.point_injective
  checkWords := Equiv.piCongrRight (fun _ => ofBits.toEquiv)
  column_eq := fun _ _ => rfl
  s := 41
  rowSplit := Profile.rows
  output := OutputFamily.pair blk128 P41 blk128_injective P41_surjective
  outRow_eq := Instance.outRow_eq
  decFail := 2 ^ (-69 : ℤ)
  dec_correct := DecBound.decBound_batch169

/-- Private output-rank charge after fixing the packet and all tag bits. -/
theorem referenceRank : RankBound reference (1/2^41) := rankBound referenceSound

theorem compactRank : RankBound compact (1/2^41) := referenceRank
variable {P : Params}

/-- The point at which the honest receiver actually uses the binding oracle.
An early response can stay in the sender buffer across a later choice. -/
def eligibleCheck (st : State P) : Option (BitVec P.wb × P.Flight4) :=
  match st.receiver, st.fromSender, st.choice with
  | .checking d, some (.response f), some _ => some (d,f)
  | _, _, _ => none

/-- Which packet a network activation checks when only the sender is corrupt. -/
def checkAtCall (st : State P) : Query P → Option (BitVec P.wb × P.Flight4)
  | .deliver 1 => eligibleCheck st
  | .inject 0 m => eligibleCheck { st with fromSender := some m }
  | _ => none

def replaceBind (G : P.BindTable) (x : Step P) : Step P :=
  (x.1, {x.2 with bind := G})

/-- No hidden classical binding query is needed for a receiver transition before the
first eligible response, including ignored packets and a receiver without a choice. -/
theorem receiverBeforeCheck (st : State P) (start : Bool) (G : P.BindTable)
    (early : eligibleCheck st = none) :
    receiverStep start {st with bind := G} = replaceBind G (receiverStep start st) := by
  rcases st with ⟨T,H,h,r,s,choice,pairs,phase,sr,sent,fromS,fromR⟩
  cases choice <;> cases phase <;> cases fromS <;> try cases ‹Message P›
  all_goals simp_all only [eligibleCheck, receiverStep, replaceBind, reduceCtorEq]
  all_goals repeat' first | rfl | split <;> simp_all
/-- A performed check always leaves the checking phase, on acceptance and on rejection. -/
theorem receiverAfterCheck (st : State P) {d f} (ready : eligibleCheck st = some (d,f))
    (start : Bool) :
    (match (receiverStep start st).2.receiver with | .waiting _ | .done _ => True | _ => False) := by
  rcases st with ⟨T,H,h,r,s,choice,pairs,phase,sr,sent,fromS,fromR⟩
  cases choice <;> cases phase <;> cases fromS <;> try cases ‹Message P›
  all_goals simp_all [eligibleCheck]
  cases heq : check T h H r d f <;> simp_all [receiverStep]
/-- With a corrupt sender, all network activations before the selected body commute
with replacing the entire binding table, except an explicit coherent binding query. -/
theorem networkBeforeCheck (q : Query P) (st : State P) (G : P.BindTable)
    (before : checkAtCall st q = none) (noQuery : q ≠ .bind) :
    network {0} q {st with bind := G} = (replaceBind G) <$> network {0} q st := by
  cases q with
  | deliver i =>
    fin_cases i <;> simp_all [network, checkAtCall, receiverBeforeCheck, replaceBind]
  | read i => simp [network, replaceBind]
  | inject i m =>
    fin_cases i
    · simp only [checkAtCall] at before
      have h := receiverBeforeCheck {st with fromSender := some m} false G before
      simp [network]
      exact h
    · simp [network, replaceBind]
  | main | first | challenge => rfl
  | bind => exact (noQuery rfl).elim
end EchoOT.BatchOT.FS
