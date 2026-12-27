import QromOT.Grouped.EightNative

/-! # Existence of bit encodings for any finite session space

The reduction is uniform over the choice of injective encodings. This
witness uses enumeration only to show that the type is inhabited. -/
noncomputable section
namespace QromOT.BatchOT.Grouped.Eight.Suite
open Cslib.Crypto.Protocols.UC.Quantum
open scoped Classical
set_option synthInstance.maxSize 3000

def rankEncoding (S : Suite) (Sid : Type) [Fintype Sid] : S.Encoding Sid :=
  let w := BitCode.rank (Σ x, S.Value x)
  let f := fun x : S.Address =>
    (⟨fun v => w.enc ⟨x,v⟩,by
      intro a b e
      exact eq_of_heq (Sigma.mk.inj (w.enc.injective e)).2⟩ : S.Value x ↪ (Fin w.width → Bool))
  { address := BitCode.rank (Sid × S.Address)
    width := w.width
    answer := f
    decode := fun x => Function.invFun (f x)
    decode_answer := fun x => Function.leftInverse_invFun (f x).injective }

end QromOT.BatchOT.Grouped.Eight.Suite
