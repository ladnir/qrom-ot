module

public import QromOT.Grouped.FSRate
public import QromOT.Grouped.FirstBank

/-! # Factoring the native table for adaptive Fiat–Shamir search -/

@[expose] public noncomputable section
namespace QromOT.BatchOT.Grouped.Shape
open scoped Classical BigOperators
open Finset
set_option synthInstance.maxSize 2400

variable {P : Params} (S : Shape P)

abbrev Dig (P : Params) := BitVec P.wb
abbrev SeedSlices (P : Params) := P.Seed → CheckSlice P
abbrev Challenges (P : Params) := Dig P → Dig P → P.Seed
abbrev Binds := S.Body → Dig P
abbrev FSBank := SeedSlices P × Challenges P × S.Binds

variable {S}

def fsRead (T : S.Table) : S.FSBank :=
  (fun r => (T ⟨.tweak,r⟩, T ⟨.check,r⟩, fun η => tag T η r),
   fun d h => T ⟨.challenge,d,h⟩, fun L => T ⟨.bind,L⟩)

def fsWrite (T : S.Table) (v : S.FSBank) : S.Table
  | ⟨.tweak,r⟩ => (v.1 r).1
  | ⟨.check,r⟩ => (v.1 r).2.1
  | ⟨.tag,η,r,j,b,x⟩ => (v.1 r).2.2 η j b x
  | ⟨.challenge,d,h⟩ => v.2.1 d h
  | ⟨.bind,L⟩ => v.2.2 L
  | x => T x

theorem fsRestore (T : S.Table) (v : S.FSBank) :
    fsWrite (fsWrite T v) (fsRead T) = T := by
  funext ⟨p,x⟩
  cases p <;> rfl

def fsPerm (S : Shape P) : Equiv.Perm (S.Table × S.FSBank) :=
  (show Function.Involutive (fun x : S.Table × S.FSBank => (fsWrite x.1 x.2, fsRead x.1)) by
    intro x
    exact Prod.ext (fsRestore ..) rfl).toPerm

theorem fsMean [Nonempty (CheckSlice P)] [Nonempty P.Seed] (f : S.Table → ℝ) :
    (𝔼 T, f T) = 𝔼 T : S.Table, 𝔼 t : SeedSlices P, 𝔼 F : Challenges P, 𝔼 H : S.Binds,
      f (fsWrite T (t,F,H)) := by
  let : Fintype S.FSBank := inferInstance
  let : Fintype S.Table := inferInstance
  have h := Fintype.expect_equiv (fsPerm S) (fun w => f (fsWrite w.1 w.2))
    (fun w => f w.1) (fun _ => rfl)
  simp only [QromOT.BatchOTq.expect_prod, Finset.expect_const Finset.univ_nonempty] at h
  exact h.symm

def pattern (T : S.Table) (K : S.G → S.A → P.KeyCoins) (L : S.Body) : S.Pattern :=
  (L.1, fun i a => decoded T L i a (P.secret (K i a)))

def badPacket (T : S.Table) (K : S.G → S.A → P.KeyCoins) (k : S.First) (L : S.Body) :=
  badSlice (pattern T K L) ((fsRead T).1 (hash T k L))

theorem put_fs (T : S.Table) (v : S.FSBank) (k : S.First) (z : S.Masks) (b : S.Bank) :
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

theorem desc (T : S.Table) (v : S.FSBank) (k : S.First) (z : S.Masks) (b : S.Bank)
    (K : S.G → S.A → P.KeyCoins) (L : S.Body) :
    badPacket (put k z (fsWrite T v) b) K k L ↔
    badSlice (pattern T K L) (v.1 (v.2.1 (T ⟨.first,k⟩) (v.2.2 L))) := by
  rw [put_fs]
  have eq : pattern (fsWrite (put k z T b) v) K L = pattern T K L := by
    have hp (i : S.G) (a : S.A) : pad (fsWrite (put k z T b) v) i a = pad T i a := by
      funext x
      exact put_other k z T b (x := ⟨.pad,i,a,x⟩) (fun _ h => by cases h) (fun _ h => by cases h)
    simp only [pattern, decoded, hp, plain, fsWrite,
      put_other k z T b (x := ⟨.shared,()⟩) (fun _ h => by cases h) (fun _ h => by cases h)]
  unfold badPacket
  rw [eq]
  simp only [hash, fsWrite,
    put_other k z T b (x := ⟨.first,k⟩) (fun _ h => by cases h) (fun _ h => by cases h)]
  rfl

end QromOT.BatchOT.Grouped.Shape
