module

public import QromOT.Grouped.FirstLaw
public import QromOT.Common.PMF
public import QromOT.Security.Receiver.Rows.Hiding

/-! # Resampling and the first-message law under arbitrary continuations -/

@[expose] public noncomputable section
namespace QromOT.BatchOT.Grouped
open QromOT.BatchOTq Cslib Cslib.Probability.PMF
local notation "𝒰" => Cslib.Probability.PMF.uniformOfFintype

variable {β : Type}

theorem Slice.sample {X I Y : Type} {V : X → Type} (A : Slice V I Y)
    [Fintype X] [DecidableEq X] [∀ x, Fintype (V x)] [Fintype I] [DecidableEq I]
    [Fintype Y] [Nonempty Y] [Nonempty (Slice.Table V)]
    (f : Slice.Table V → PMF β) :
    (𝒰 (Slice.Table V)).bind f =
      (𝒰 (Slice.Table V)).bind fun T => (𝒰 (I → Y)).bind fun v => f (A.write T v) := by
  have h := uniformOfFintype_bind_bijective A.exchange.bijective
    (k := fun x => f x.1) (fun _ => rfl)
  simpa only [uniform_prod_bind, Slice.exchange, Function.Involutive.toPerm,
    Equiv.coe_fn_mk, PMF.bind_const] using h.symm

namespace Shape
variable {P : Params} {S : Shape P} [Nonempty S.Table] [Nonempty S.D]

theorem first_pmf (r : S.Receiver) (hp : ∀ z : P.Pad, z + z = 0)
    (f : S.Table → S.First → S.Receiver → PMF β) :
    ((𝒰 S.Table).bind fun T => (𝒰 (S.G → P.Pad)).bind fun z =>
      (𝒰 (S.G → P.Pad)).bind fun l => f T (first T {r with z,l}) {r with z,l}) =
    ((𝒰 S.Table).bind fun T => (𝒰 S.First).bind fun k => (𝒰 S.Masks).bind fun u =>
      (𝒰 S.Keys).bind fun K => f (program k u T (chosen r K (pub T r))) k (restored r k u)) := by
  let F (x : S.HonestDraw) :=
    let t := {r with z := x.2.1,l := x.2.2.1}
    f x.1 (first x.1 t) t
  have he : ∀ x : S.KeyDraw, F ((firstEquiv r hp).symm x) =
      f (program x.2.1 x.2.2.1 x.1 (chosen r x.2.2.2 (pub x.1 r)))
        x.2.1 (restored r x.2.1 x.2.2.1) := by
    rintro ⟨T,k,u,K⟩
    change f _ (first (program k u T (chosen r K (pub T r))) (restored r k u)) _ = _
    rw [first_program r hp]
    rfl
  have h := uniformOfFintype_bind_bijective (firstEquiv r hp).symm.bijective
    (k := F) (fun x => (he x).symm)
  simpa only [HonestDraw, KeyDraw, Bank, uniform_prod_bind, F, PMF.bind_const] using h.symm

end Shape
end QromOT.BatchOT.Grouped
