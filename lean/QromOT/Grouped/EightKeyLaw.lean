import QromOT.Grouped.EightOracle
import QromOT.Grouped.FirstPMF

/-! # First packet and all of its inner and outer cells

This specializes the first-packet bijection in FirstLaw to eight keys.
The caller may keep the entire completed table and the selected secret.
-/
noncomputable section
namespace QromOT.BatchOT.Grouped.Eight.Suite

open QromOT.BatchOTq Cslib Cslib.Probability.PMF
local notation "𝒰" => Cslib.Probability.PMF.uniformOfFintype
set_option synthInstance.maxSize 3000
set_option maxHeartbeats 1200000

variable {S : Suite}

def publicKeys (T : S.Book) (r : S.TapeR) := fun i => S.pub (T ⟨.matrix,i⟩) (r.secret i)
def firstPacket (T : S.Book) (r : S.TapeR) := fun i =>
  layout.hideKey ((table T).outer i) ((table T).inner i) (r.choice i)
    (publicKeys T r i) (r.z i) (r.l i)
def openKeys (T : S.Book) (k : S.KeysMsg) := fun i =>
  layout.openKey ((table T).outer i) ((table T).inner i) (k i)

theorem selected_key (T : S.Book) (r : S.TapeR) (hp : ∀ z : Pad, z + z = 0) (i : S.G) :
    openKeys T (firstPacket T r) i (r.choice i) = publicKeys T r i :=
  layout.open_hide _ _ hp _ _ _ _

abbrev CellIndex (S : Suite) := S.G × Digit
abbrev Masks (S : Suite) := S.CellIndex → Pad
abbrev CellKeys (S : Suite) := S.CellIndex → Ring.Triple
abbrev KeyBank (S : Suite) := S.Masks × S.CellKeys

def innerBank (k : S.KeysMsg) : Grouped.Slice S.Value S.CellIndex Pad where
  cell := ⟨fun j => ⟨.inner,j.1,j.2,layout.inner (k j.1) j.2⟩, by
    rintro ⟨i,a⟩ ⟨j,b⟩ h
    simp only [Sigma.mk.injEq, heq_eq_eq, Prod.mk.injEq] at h
    exact Prod.ext h.2.1 h.2.2.1⟩
  code _ := Equiv.refl _

def outerBank (z : S.Masks) : Grouped.Slice S.Value S.CellIndex Ring.Triple where
  cell := ⟨fun j => ⟨.outer,j.1,j.2,z j⟩, by
    rintro ⟨i,a⟩ ⟨j,b⟩ h
    simp only [Sigma.mk.injEq, heq_eq_eq, Prod.mk.injEq] at h
    exact Prod.ext h.2.1 h.2.2.1⟩
  code _ := Equiv.refl _

variable (k : S.KeysMsg) (z : S.Masks) (T : S.Book)

def bank : S.KeyBank := ((innerBank k).read T,(outerBank z).read T)

def put (v : S.KeyBank) : S.Book :=
  (outerBank z).write ((innerBank k).write T v.1) v.2

theorem put_inner (v : S.KeyBank) (j : S.CellIndex) :
    put k z T v ((innerBank k).cell j) = v.1 j := by
  unfold put
  rw [Grouped.Slice.miss _ _ _ (fun _ h => by cases h), Grouped.Slice.at_cell]
  rfl

theorem put_outer (v : S.KeyBank) (j : S.CellIndex) :
    put k z T v ((outerBank z).cell j) = v.2 j := by
  unfold put
  rw [Grouped.Slice.at_cell]
  rfl

theorem put_other (v : S.KeyBank) {x : S.Address}
    (hi : ∀ j, (innerBank k).cell j ≠ x) (ho : ∀ j, (outerBank z).cell j ≠ x) :
    put k z T v x = T x := by rw [put, Grouped.Slice.miss _ _ _ ho, Grouped.Slice.miss _ _ _ hi]

theorem bank_put (v : S.KeyBank) : bank k z (put k z T v) = v :=
  Prod.ext (funext (put_inner k z T v)) (funext (put_outer k z T v))

theorem put_twice (v w : S.KeyBank) : put k z (put k z T v) w = put k z T w := by
  funext x
  by_cases i : ∃ j, (innerBank k).cell j = x
  · obtain ⟨j,rfl⟩ := i
    rw [put_inner, put_inner]
  by_cases o : ∃ j, (outerBank z).cell j = x
  · obtain ⟨j,rfl⟩ := o
    rw [put_outer, put_outer]
  simp only [put_other _ _ _ _ (not_exists.mp i) (not_exists.mp o)]

theorem put_bank : put k z T (bank k z T) = T := by
  unfold put bank
  simp only [Grouped.Slice.restore]

theorem pub_put (v : S.KeyBank) (r : S.TapeR) :
    publicKeys (put k z T v) r = publicKeys T r := by
  funext i
  unfold publicKeys
  rw [put_other _ _ _ _ (fun _ h => by cases h) (fun _ h => by cases h)]

def keyMask (j : S.CellIndex) := (layout.view j.2 (k j.1).2).2

def prescribe (K : S.CellKeys) : S.KeyBank :=
  (fun j => z j - keyMask k j, fun j => K j - (k j.1).1)

def program (K : S.CellKeys) := put k z T (prescribe k z K)

def opened : S.Masks := fun j => keyMask k j + (innerBank k).read T j

theorem opened_program (K : S.CellKeys) : opened k (program k z T K) = z := by
  funext j
  change keyMask k j + (bank k z (put k z T (prescribe k z K))).1 j = z j
  rw [bank_put]
  simp [prescribe]

theorem keys_program (K : S.CellKeys) (j : S.CellIndex) :
    openKeys (program k z T K) k j.1 j.2 = K j := by
  change (k j.1).1 + program k z T K ⟨.outer,j.1,j.2,opened k (program k z T K) j⟩ = K j
  rw [opened_program]
  change (k j.1).1 + (bank k z (put k z T (prescribe k z K))).2 j = K j
  rw [bank_put]
  simp [prescribe]


section
variable (r : S.TapeR)

def chosen (K : S.CellKeys) (w : S.G → Ring.Triple) : S.CellKeys :=
  fun j => if j.2 = r.choice j.1 then w j.1 else K j

def project {Y : Type} (f : S.CellIndex → Y) (i : S.G) := f (i,r.choice i)

def innerPads (k : S.KeysMsg) (i : S.G) := (layout.view (r.choice i) (k i).2).1

def allKeys (T : S.Book) (k : S.KeysMsg) : S.CellKeys := fun j => openKeys T k j.1 j.2

theorem prescribe_read (T : S.Book) (k : S.KeysMsg) :
    prescribe k (opened k T) (allKeys T k) = bank k (opened k T) T := by
  refine Prod.ext (funext fun j => ?_) (funext fun j => ?_)
  · exact add_sub_cancel_left _ _
  · change (k j.1).1 + (bank k (opened k T) T).2 j - (k j.1).1 = _
    exact add_sub_cancel_left _ _

theorem opened_first (hp : ∀ z : Pad, z + z = 0) (T : S.Book) :
    project r (opened (firstPacket T r) T) = r.z := by
  funext i
  change (layout.view (r.choice i) (firstPacket T r i).2).2 +
    (show Pad from T ⟨.inner,i,r.choice i,(firstPacket T r i).1,
      (layout.view (r.choice i) (firstPacket T r i).2).1⟩) = _
  let F (a : Digit) (z : Pad) : Ring.Triple := T ⟨.outer,i,a,z⟩
  let H (a : Digit) (t : Ring.Triple) (l : Pad) : Pad := T ⟨.inner,i,a,t,l⟩
  have aux (a : Digit) (l z : Pad) (w : Ring.Triple) :
      layout.outer H (layout.hideKey F H a w z l) a = z := by
    simp [Layout.outer, Layout.hideKey, add_assoc, hp]
  exact aux _ _ _ _

theorem inner_first (T : S.Book) : innerPads r (firstPacket T r) = r.l := by
  funext i
  simp [innerPads, firstPacket, Layout.hideKey]

def restored (k : S.KeysMsg) (z : S.Masks) : S.TapeR :=
  {r with z := project r z, l := innerPads r k}

theorem first_program (hp : ∀ z : Pad, z + z = 0) (T : S.Book)
    (k : S.KeysMsg) (z : S.Masks) (K : S.CellKeys) :
    firstPacket (program k z T (chosen r K (publicKeys T r))) (restored r k z) = k := by
  let A := chosen r K (publicKeys T r)
  let T' := program k z T A
  have hpub : publicKeys T' (restored r k z) = publicKeys T r := pub_put k z T _ r
  have hin (i : S.G) :
      (show Pad from T' ⟨.inner,i,r.choice i,(k i).1,innerPads r k i⟩) =
        z (i,r.choice i) - keyMask k (i,r.choice i) :=
    put_inner k z T (prescribe k z A) (i,r.choice i)
  have hout (i : S.G) :
      (show Ring.Triple from T' ⟨.outer,i,r.choice i,z (i,r.choice i)⟩) =
        publicKeys T r i - (k i).1 := by
    have h := put_outer k z T (prescribe k z A) (i,r.choice i)
    exact h.trans (by simp [prescribe,A,chosen]; rfl)
  funext i
  change firstPacket T' (restored r k z) i = k i
  unfold firstPacket Layout.hideKey
  rw [hpub]
  change (publicKeys T r i - (show Ring.Triple from T' ⟨.outer,i,r.choice i,z (i,r.choice i)⟩),
    (layout.view (r.choice i)).symm (innerPads r k i,
      z (i,r.choice i) + (show Pad from T' ⟨.inner,i,r.choice i,
        publicKeys T r i - (show Ring.Triple from T' ⟨.outer,i,r.choice i,z (i,r.choice i)⟩),
        innerPads r k i⟩))) = _
  rw [hout, sub_sub_cancel, hin, ← add_sub_assoc, hp, zero_sub]
  have hneg (w : Pad) : -w = w := neg_eq_of_add_eq_zero_left (hp w)
  rw [hneg]
  simp [innerPads,keyMask]

abbrev HonestDraw (S : Suite) :=
  S.Book × (S.G → Pad) × (S.G → Pad) × S.KeyBank × (S.G → Ring.Triple)

abbrev KeyDraw (S : Suite) := S.Book × S.KeysMsg × S.Masks × S.CellKeys

def forward : S.HonestDraw → S.KeyDraw
  | (T,z,l,v,w) =>
    let k := firstPacket T {r with z,l}
    let u := opened k T
    (put k u T v, k, u, chosen r (allKeys T k) w)

def backward : S.KeyDraw → S.HonestDraw
  | (T,k,u,K) =>
    (program k u T (chosen r K (publicKeys T r)), project r u, innerPads r k,
      bank k u T, project r K)

theorem unroll (hp : ∀ z : Pad, z + z = 0) :
    Function.LeftInverse (backward r) (forward r) := by
  rintro ⟨T,z,l,v,w⟩
  let t := {r with z,l}
  let k := firstPacket T t
  let u := opened k T
  have h : chosen r (chosen r (allKeys T k) w) (publicKeys (put k u T v) r) = allKeys T k := by
    rw [pub_put]
    funext j
    obtain ⟨i,a⟩ := j
    by_cases e : a = r.choice i
    · subst a
      exact (show chosen r (chosen r (allKeys T k) w) (publicKeys T r) (i,r.choice i) =
        publicKeys T r i from by simp [chosen]).trans (selected_key T t hp i).symm
    · simp [chosen,e]
  refine Prod.ext ?_ (Prod.ext (opened_first t hp T) (Prod.ext (inner_first t T)
      (Prod.ext (bank_put k u T v) ?_)))
  · change program k u (put k u T v)
      (chosen r (chosen r (allKeys T k) w) (publicKeys (put k u T v) r)) = T
    rw [h, program, prescribe_read, put_twice, put_bank]
  · change project r (chosen r (allKeys T k) w) = w
    funext i
    simp [project, chosen]

theorem reroll (hp : ∀ z : Pad, z + z = 0) :
    Function.RightInverse (backward r) (forward r) := by
  rintro ⟨T,k,u,K⟩
  let w := chosen r K (publicKeys T r)
  let t := program k u T w
  let k' := firstPacket t (restored r k u)
  change (put k' (opened k' t) t (bank k u T),k',opened k' t,
      chosen r (allKeys t k') (project r K)) = (T,k,u,K)
  have hk : k' = k := first_program r hp T k u K
  rw [hk, show opened k t = u from opened_program k u T w]
  refine Prod.ext ?_ (Prod.ext rfl (Prod.ext rfl ?_))
  · unfold t program
    rw [put_twice, put_bank]
  · have ha : allKeys t k = w := funext (keys_program k u T w)
    rw [ha]
    funext j
    obtain ⟨i,a⟩ := j
    by_cases e : a = r.choice i <;> simp [w, chosen, project, e]

def firstEquiv (hp : ∀ z : Pad, z + z = 0) : S.HonestDraw ≃ S.KeyDraw :=
  ⟨forward r, backward r, unroll r hp, reroll r hp⟩


end

variable {β : Type}
theorem first_pmf (r : S.TapeR) (hp : ∀ z : Pad, z + z = 0)
    (f : S.Book → S.KeysMsg → S.TapeR → PMF β) :
    ((𝒰 S.Book).bind fun T => (𝒰 (S.G → Pad)).bind fun z =>
      (𝒰 (S.G → Pad)).bind fun l => f T (firstPacket T {r with z,l}) {r with z,l}) =
    ((𝒰 S.Book).bind fun T => (𝒰 S.KeysMsg).bind fun k => (𝒰 S.Masks).bind fun u =>
      (𝒰 S.CellKeys).bind fun K => f (program k u T (chosen r K (publicKeys T r))) k (restored r k u)) := by
  let F (x : S.HonestDraw) :=
    let t := {r with z := x.2.1,l := x.2.2.1}
    f x.1 (firstPacket x.1 t) t
  have he : ∀ x : S.KeyDraw, F ((firstEquiv r hp).symm x) =
      f (program x.2.1 x.2.2.1 x.1 (chosen r x.2.2.2 (publicKeys x.1 r)))
        x.2.1 (restored r x.2.1 x.2.2.1) := by
    rintro ⟨T,k,u,K⟩
    change f _ (firstPacket (program k u T (chosen r K (publicKeys T r))) (restored r k u)) _ = _
    rw [first_program r hp]
    rfl
  have h := uniformOfFintype_bind_bijective (firstEquiv r hp).symm.bijective
    (k := F) (fun x => (he x).symm)
  simpa only [HonestDraw, KeyDraw, KeyBank, uniform_prod_bind, F, PMF.bind_const] using h.symm

end QromOT.BatchOT.Grouped.Eight.Suite
