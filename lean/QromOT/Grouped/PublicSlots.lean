import QromOT.Grouped.PublicCorrection
/-! # Erasing the unused public slots after fixing the correction

The final message can depend on inputs arriving after the checks.
No reprogramming is needed during execution in this comparison.
-/
noncomputable section
namespace QromOT.BatchOT.Grouped.Shape.Encoding
open Cslib Cslib.Quantum Cslib.Crypto.Protocols.UC Cslib.Crypto.Protocols.UC.Quantum
open Cslib.Crypto.Protocols.UC.Quantum.ProgrammableRO (State)
open QromOT.BatchOTq
set_option synthInstance.maxSize 2400
set_option maxHeartbeats 340000
variable {P : Params} {S : Shape P}

namespace PublicRun
open Finset Cslib.Probability.PMF
open scoped Classical BigOperators
local notation "𝒰" => Cslib.Probability.PMF.uniformOfFintype

open Hidden (Odd Noise Masks)
open QromOT.BatchOT.Grouped.Shape.Encoding.Transcript (CoreSame avg_le)

variable (L : S.Table → S.Body) (k : S.First) (s : S.Sender) (u : Correction P)
    (f : P.Pairs → P.Pairs) (T : S.Table) (δ : Odd P) (w : Noise P) (p : Hidden.Masks P)

def Stable := ∀ T U, CoreSame T U → L U = L T
def visible := fixed T s k (L T,tags T s (hash T k (L T)) δ.val) δ.val u f

def openBook : Book S :=
  let c := hash T k (L T)
  ⟨k,(L T,fun j v =>
      let z := mix (checks T c j) s.base
      if v = P.π z then tag T s.salt c j v z else w (s.salt,c,j)),
    fun _ => u,fun _ m => Hidden.hiddenPayload T s u
      (fun j => f m j (recover s u j + 1) + p j) (select (f m) (recover s u))⟩

def slotView : Hidden.View S := ⟨T,s,w,some (u,p)⟩

theorem fresh_reply (m : P.Pairs) :
    send (Hidden.edited (slotView s u T w p) δ) s m δ.val u =
    Hidden.hiddenPayload T s u (fun j => m j (recover s u j + 1) + p j)
      (select m (recover s u)) := by
  let y := fun j => m j (recover s u j + 1) + p j
  have eq : Hidden.padValue s u m y = p := by funext j; simp [Hidden.padValue,y]
  have h := Hidden.agrees (Hidden.embedded T s.base δ w) s δ u m y
  rw [eq] at h
  simp only [Hidden.hiddenPayload,output,Hidden.tag_miss _ _ _ _ (by decide : Purpose.output ≠ .tag)] at h
  exact h

theorem exchange_slots (hl : Stable L) :
    visible L k s u f (Hidden.edited (slotView s u T w p) δ) δ = openBook L k s u f T w p := by
  let V := Hidden.edited (slotView s u T w p) δ
  let U := Hidden.embedded T s.base δ w
  have off (d : Purpose) (hd : d ≠ .output) (a : S.Input d) : V ⟨d,a⟩ = U ⟨d,a⟩ :=
    Slice.miss (Hidden.outputs s δ u) _ _ (fun _ e => hd (congrArg Sigma.fst e.symm))
  have hc : CoreSame T V := fun d ht ho a =>
    (off d ho a).trans (Hidden.tag_miss T s.base δ w ht a)
  have ht (c) : tags V s c δ.val = tags U s c δ.val := by
    funext j v
    unfold tags checks tag
    rw [off .check (by decide),off .tag (by decide)]
  have hh : hash V k (L V) = hash T k (L T) := by
    unfold hash
    rw [hl _ _ hc,hc .challenge (by decide) (by decide),
      hc .first (by decide) (by decide),hc .bind (by decide) (by decide)]
  change fixed V s k (L V,tags V s (hash V k (L V)) δ.val) δ.val u f = _
  rw [hh,hl _ _ hc,ht,show U = Hidden.embedded T s.base δ w from rfl,Hidden.tag_reply]
  simp only [fixed,openBook,V,fresh_reply]

theorem fresh_mean (g : S.Table → ℝ) :
    (𝔼 T, g T) = 𝔼 T, 𝔼 w, 𝔼 p, g (Hidden.edited (slotView s u T w p) δ) := by
  rw [Slice.resample (Hidden.outputs s δ u) (fun T _ => g T)]
  exact Hidden.tags_mean s.base δ (fun T => 𝔼 p, g ((Hidden.outputs s δ u).write T p))

end PublicRun
end QromOT.BatchOT.Grouped.Shape.Encoding
