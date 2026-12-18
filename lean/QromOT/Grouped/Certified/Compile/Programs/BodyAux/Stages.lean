import QromOT.Grouped.Certified.Compile.Programs.BodyAux.Gathers

/-! # X1p2a: the stages of `makeBody`, compiled

Each stage is compiled over any fetcher with the orders, taking the values read so far as
functions of the index (with polynomial-time words where the rest of the program needs them).
The next stage runs over `Fetcher.ext`, the fetcher over the index extended by the raw word of
the read just made.
-/
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1600000
set_option synthInstance.maxSize 4096

namespace QromOT.BatchOT.Grouped.Lattice.Certified
open Cslib Cslib.Quantum Cslib.Crypto Cslib.Probability
open Cslib.Crypto.Protocols.UC Cslib.Crypto.Protocols.UC.Quantum
open Turing.MultiTapeTM ComputableInPolyTime
open QromOT.BatchOTq QromOT.BatchOT.Grouped.Shape QromOT.BatchOT.Grouped.Shape.Encoding
open QromOT.BatchOT.Global.SimQPT (WordStage)
open QromOT.BatchOT.Global.CertifiedNetworkPorts (word)
open FS.Growing FourWay
open FourWay.State (sender)
open BodyAux

theorem BodyAux.shared_word (k : ℕ) (u : (shape k).Input .shared) :
    word (inputCode k .shared) u = [] :=
  List.eq_nil_of_length_eq_zero (by
    rw [QromOT.BatchOT.Global.CertifiedPartyUniform.length_word]; rfl)

section Stages
variable {Op : Type} [DecidableEq Op] {β : Type} {e : β ↪ List Bool} {κ : β → ℕ}
  (G : Fetcher Op e κ) (hG : G.Orders) (hκ : ComputableInPolyTime κ e encUnary)
  (s : (b : β) → (shape (κ b)).Sender)
  (hs : ComputableInPolyTime (fun b => word (sender (κ b)) (s b)) e encBits)
  (δ : (b : β) → (batch (κ b)).L)
  (hδ : ComputableInPolyTime (fun b => word (bitsCode (label (κ b))) (δ b)) e encBits)
  (DU : (b : β) → (batch (κ b)).SharedPub)

/-- After the keys: gather the prepared pairs, return the body. -/
def Compiled.afterKeys (A : (b : β) → Fin (n (κ b)) → (batch (κ b)).RowPub)
    (hA : ComputableInPolyTime (fun b => word (matrixGather (κ b)) (A b)) e encBits)
    (K : (b : β) → Fin (n (κ b)) → Layout.Digit → (batch (κ b)).Key)
    (hK : ComputableInPolyTime (fun b => word (keysGather (κ b)) (K b)) e encBits) :
    Compiled G (fun b => Wire.body (κ b)) (fun b => stage₃ (s b) (δ b) (DU b) (A b) (K b)) :=
  -- lifted facts, elaborated without an expected type
  have hκ₁ := lift₁ hκ
  have hs₁ := lift₁ hs
  have hA₁ := lift₁ hA
  have hK₁ := lift₁ hK
  have hw := ppt_comp width_valuesGather hκ
  have hV := fullDec_ppt (fun b => valuesGather (κ b)) (fun b => full_valuesGather (κ b)) hw
  have hx := bodyVal_ppt hκ₁ (fun c => s c.1) hs₁ (fun c => DU c.1) (fun c => A c.1) hA₁
    (fun c => K c.1) hK₁ (fun c => fullDec (valuesGather (κ c.1)) (full_valuesGather (κ c.1)) c.2)
    hV
  Compiled.bindD G (Compiled.valuesAll G hG hκ s hs δ hδ) (fun b => full_valuesGather (κ b))
    (fun b V => Pure.pure (bodyVal (s b) (DU b) (A b) (K b) V))
    (Compiled.pure (Fetcher.ext G)
      (fun c => bodyVal (s c.1) (DU c.1) (A c.1) (K c.1)
        (fullDec (valuesGather (κ c.1)) (full_valuesGather (κ c.1)) c.2)) hx)

/-- After the matrices: gather the keys, then `afterKeys`. -/
def Compiled.afterMatrices (k : (b : β) → (shape (κ b)).First)
    (hk : ComputableInPolyTime (fun b => word (Wire.first (κ b)) (k b)) e encBits)
    (A : (b : β) → Fin (n (κ b)) → (batch (κ b)).RowPub)
    (hA : ComputableInPolyTime (fun b => word (matrixGather (κ b)) (A b)) e encBits) :
    Compiled G (fun b => Wire.body (κ b)) (fun b => stage₂ (s b) (k b) (δ b) (DU b) (A b)) :=
  have hκ₁ := lift₁ hκ
  have hs₁ := lift₁ hs
  have hδ₁ := lift₁ hδ
  have hA₁ := lift₁ hA
  have hw := ppt_comp width_keysGather hκ
  have hK := fullDec_ppt (fun b => keysGather (κ b)) (fun b => full_keysGather (κ b)) hw
  Compiled.bindD G (Compiled.keysAll G hG hκ k hk) (fun b => full_keysGather (κ b))
    (fun b K => stage₃ (s b) (δ b) (DU b) (A b) K)
    (Compiled.afterKeys (Fetcher.ext G) (hG.comap _ _ _) hκ₁ (fun c => s c.1) hs₁
      (fun c => δ c.1) hδ₁ (fun c => DU c.1) (fun c => A c.1) hA₁
      (fun c => fullDec (keysGather (κ c.1)) (full_keysGather (κ c.1)) c.2) hK)

/-- After the shared value: gather the matrices, then `afterMatrices`. -/
def Compiled.afterShared (k : (b : β) → (shape (κ b)).First)
    (hk : ComputableInPolyTime (fun b => word (Wire.first (κ b)) (k b)) e encBits) :
    Compiled G (fun b => Wire.body (κ b)) (fun b => stage₁ (s b) (k b) (δ b) (DU b)) :=
  have hκ₁ := lift₁ hκ
  have hs₁ := lift₁ hs
  have hδ₁ := lift₁ hδ
  have hk₁ := lift₁ hk
  have hw := ppt_comp width_matrixGather hκ
  have hA := fullDec_ppt (fun b => matrixGather (κ b)) (fun b => full_matrixGather (κ b)) hw
  Compiled.bindD G (Compiled.matrices G hG hκ) (fun b => full_matrixGather (κ b))
    (fun b A => stage₂ (s b) (k b) (δ b) (DU b) A)
    (Compiled.afterMatrices (Fetcher.ext G) (hG.comap _ _ _) hκ₁ (fun c => s c.1) hs₁
      (fun c => δ c.1) hδ₁ (fun c => DU c.1) (fun c => k c.1) hk₁
      (fun c => fullDec (matrixGather (κ c.1)) (full_matrixGather (κ c.1)) c.2) hA)

end Stages

end QromOT.BatchOT.Grouped.Lattice.Certified
