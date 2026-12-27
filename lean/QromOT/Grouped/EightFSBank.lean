import QromOT.Grouped.EightCutMass

/-! # Fiat–Shamir tables for the eight-way sender -/

noncomputable section
namespace QromOT.BatchOT.Grouped.Eight.Suite.SenderGame
open Cslib Protocol Finset
open scoped Classical BigOperators
set_option synthInstance.maxSize 3000
set_option maxHeartbeats 1500000

abbrev Pattern (S : Suite) := Salt × Labels S
abbrev CheckSlice (S : Suite) :=
  {x : Seed // S.π x = 0} × S.CheckCoins × (Salt → S.J → Bit → Seed → Bit)
abbrev SeedSlices (S : Suite) := Challenge → CheckSlice S
abbrev Challenges := Digest → Digest → Challenge
abbrev Binds (S : Suite) := Body S.G → Digest
abbrev FSBank (S : Suite) := SeedSlices S × Challenges × Binds S

variable {S : Suite}

instance inhabitedSlice : Nonempty (CheckSlice S) :=
  ⟨⟨0,map_zero S.π⟩,Classical.ofNonempty,0⟩

def fsRead (T : S.Book) : (FSBank S) :=
  (fun r => (T ⟨.tweak,r⟩, T ⟨.check,r⟩, fun η => (table T).tag η r),
   fun d h => T ⟨.challenge,d,h⟩, fun L => T ⟨.bind,L⟩)

def fsWrite (T : S.Book) (v : (FSBank S)) : S.Book
  | ⟨.tweak,r⟩ => (v.1 r).1
  | ⟨.check,r⟩ => (v.1 r).2.1
  | ⟨.tag,η,r,j,b,x⟩ => (v.1 r).2.2 η j b x
  | ⟨.challenge,d,h⟩ => v.2.1 d h
  | ⟨.bind,L⟩ => v.2.2 L
  | x => T x

theorem fsRestore (T : S.Book) (v : (FSBank S)) :
    fsWrite (fsWrite T v) (fsRead T) = T := by
  funext ⟨p,x⟩
  cases p <;> rfl

def fsPerm (S : Suite) : Equiv.Perm (S.Book × (FSBank S)) :=
  (show Function.Involutive (fun x : S.Book × (FSBank S) => (fsWrite x.1 x.2, fsRead x.1)) by
    intro x
    exact Prod.ext (fsRestore ..) rfl).toPerm

theorem fsMean (f : S.Book → ℝ) :
    (𝔼 T, f T) = 𝔼 T : S.Book, 𝔼 t : SeedSlices S, 𝔼 F : Challenges, 𝔼 H : Binds S,
      f (fsWrite T (t,F,H)) := by
  let : Fintype (FSBank S) := inferInstance
  let : Fintype S.Book := inferInstance
  have h := Fintype.expect_equiv (fsPerm S) (fun w => f (fsWrite w.1 w.2))
    (fun w => f w.1) (fun _ => rfl)
  simp only [QromOT.BatchOTq.expect_prod, Finset.expect_const Finset.univ_nonempty] at h
  exact h.symm


def pattern (T : S.Book) (K : Secrets S) (L : Body S.G) : Pattern S :=
  (L.η,fun i a j =>
    let D := (table T).shifts L.ξ a
    let t := S.decode (table T).offset (K i a) (L.heads i) (L.hints i a) D
    mask L i a j + (table T).pads L.ξ i a t j)

def adjusted (v : Pattern S) (γ : Seed) (i : S.G) (a : Digit) (j : Index) :=
  v.2 i a j + a j • γ

def badSlice (v : Pattern S) (ω : CheckSlice S) : Prop :=
  let c := adjusted v ω.1.val
  (∃ i, ¬ Function.Injective (c i)) ∨
    ¬ Separates S.π (S.columns ω.2.1) (ω.2.2 v.1) (selected c)

theorem put_fs (T : S.Book) (v : FSBank S) (k : S.KeysMsg) (z : S.Masks) (b : S.KeyBank) :
    put k z (fsWrite T v) b = fsWrite (put k z T b) v := by
  funext x
  by_cases i : ∃ j, (innerBank k).cell j = x
  · obtain ⟨j,rfl⟩ := i
    exact (put_inner ..).trans (put_inner k z T b j).symm
  by_cases o : ∃ j, (outerBank z).cell j = x
  · obtain ⟨j,rfl⟩ := o
    exact (put_outer ..).trans (put_outer k z T b j).symm
  rw [put_other _ _ _ _ (not_exists.mp i) (not_exists.mp o)]
  have e := put_other k z T b (not_exists.mp i) (not_exists.mp o)
  obtain ⟨p,x⟩ := x
  cases p <;> first | rfl | exact e.symm

theorem desc (T : S.Book) (v : FSBank S) (k : S.KeysMsg) (z : S.Masks) (b : S.KeyBank)
    (K : Secrets S) (L : Body S.G) :
    badPacket (put k z (fsWrite T v) b) K k L ↔
    badSlice (pattern T K L) (v.1 (v.2.1 (T ⟨.first,k⟩) (v.2.2 L))) := by
  rw [put_fs]

  let U := fsWrite (put k z T b) v
  have he : pattern U K L = pattern T K L := by
    refine Prod.ext rfl ?_
    funext i a j
    have hp (x : Seed) : (table U).pads L.ξ i a x = (table T).pads L.ξ i a x :=
      put_other k z T b (x := ⟨.pad,L.ξ,i,a,x⟩) (fun _ h => by cases h) (fun _ h => by cases h)
    have ho : (table U).offset = (table T).offset :=
      put_other k z T b (x := ⟨.offset,()⟩) (fun _ h => by cases h) (fun _ h => by cases h)
    have hs : (table U).shifts L.ξ a = (table T).shifts L.ξ a :=
      put_other k z T b (x := ⟨.shift,L.ξ,a⟩) (fun _ h => by cases h) (fun _ h => by cases h)
    simp only [pattern, hp, ho, hs]
  have hf : U ⟨.first,k⟩ = T ⟨.first,k⟩ :=
    put_other k z T b (x := ⟨.first,k⟩) (fun _ h => by cases h) (fun _ h => by cases h)
  rw [← he,← hf]
  rfl

end QromOT.BatchOT.Grouped.Eight.Suite.SenderGame
