module

public import QromOT.Grouped.Redact
public import QromOT.Grouped.PadSwap

/-! # Exactly which data the packet needs after tail replacement -/

@[expose] public noncomputable section
namespace QromOT.BatchOT.Grouped

open QromOT.BatchOTq.Receiver.Rows
open PadSwap

/-- The public extra data needs a pad, but never a seed. A retained tail
also needs the seed. Direct encryption has no extra data. -/
class Disclosure {L I : Type} [AddCommGroup L] (c : Codec L I) where
  coins : L → c.Random
  expose : Option L × (I → L) → (I → L) → L × c.Extra
  full : ∀ J z x, expose (some z,J z) x = c.pack J (coins z) x
  hide : ∀ J z x, (expose (none,J z) x).2 = (c.pack J (coins z) x).2
  shift : ∀ p x y, (expose (none,p + (x - y)) y).2 = (expose (none,p) x).2

instance direct_disclosure (L : Type) [AddCommGroup L] : Disclosure (Codec.direct L) where
  coins _ := ()
  expose _ x := (x (),())
  full _ _ _ := rfl
  hide _ _ _ := rfl
  shift _ _ _ := rfl

instance masked_disclosure (L I : Type) [AddCommGroup L] [Module (ZMod 2) L]
    [DecidableEq L] [Fintype L] [DecidableEq I] [Fintype I] : Disclosure (Codec.masked L I) where
  coins z := z
  expose p x := (p.1.getD 0, x + p.2)
  full _ _ _ := rfl
  hide _ _ _ := rfl
  shift p x y := by
    change y + (p + (x - y)) = x + p
    abel

namespace Shape
variable {P : Params} {S : Shape P} (H : RowHiding P)
abbrev Seeds (S : Shape P) := S.G × S.A → P.L
abbrev View (S : Shape P) := S.G × S.A → Option P.L × (S.I → P.L)
abbrev Draw (S : Shape P) := Source (S.G × S.A) P.L (S.I → P.L)

def branchLabel (r : P.Row → P.L) (δ : P.L) (j : S.G × S.A) (l : S.I) :=
  r (S.coord (j.1,l)) + S.bits j.2 l • δ

variable [Disclosure S.codec]
def exposed (r : P.Row → P.L) (δ : P.L) (V : S.View) : S.Packed :=
  fun i a => Disclosure.expose (c := S.codec) (V (i,a)) (branchLabel (S := S) r δ (i,a))

def withSeeds (s : S.Sender) (z : S.Seeds) : S.Sender :=
  {s with randomness := fun i a => Disclosure.coins (c := S.codec) (z (i,a))}

def oracleView (T : S.Table) (keep : S.Keep) (z : S.Seeds) : S.View :=
  realView (Function.uncurry keep) z (fun j => pad T j.1 j.2)

theorem packet_view (both : Passive.BothTails P H) (T : S.Table) (s : S.Sender)
    (k : S.First) (keep : S.Keep) (v : Tails H S) (δ : P.L) (z : S.Seeds) :
    packet H T s k keep v (exposed s.base δ (oracleView T keep z)) =
    packet H T s k keep v (encode T (withSeeds s z) δ) := by
  apply packet_eq H both
  · intro i a ha
    simp only [exposed, oracleView, realView, Function.uncurry, ha, ↓reduceIte]
    exact congrArg Prod.fst (Disclosure.full (c := S.codec) (pad T i a) (z (i,a)) _)
  · intro i a
    by_cases ha : keep i a = true
    · simp only [exposed, oracleView, realView, Function.uncurry, ha, ↓reduceIte]
      exact congrArg Prod.snd (Disclosure.full (c := S.codec) (pad T i a) (z (i,a)) _)
    · simp only [exposed, oracleView, realView, Function.uncurry, ha]
      exact Disclosure.hide (c := S.codec) (pad T i a) (z (i,a)) _

end Shape
end QromOT.BatchOT.Grouped
