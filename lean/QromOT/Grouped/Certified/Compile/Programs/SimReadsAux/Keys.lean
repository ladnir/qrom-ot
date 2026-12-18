import QromOT.Grouped.Certified.Compile.Programs.BodyAux.Gathers
import QromOT.Grouped.Certified.Sample.Codes
import QromOT.Grouped.SimReads

/-! # X1s1: the simulator's public keys

`Reads.publicKeys K` (corrupt sender: the simulator generates all the keys):

```
gather fun i => fetch .matrix i  >>=  fun A => pure fun p => P.pubKey (A p.1) (K p.1 p.2)
```

The gather is `Compiled.matrices` (X1p2a, order `finEnum (n k)`); the keys are the loop
`keysWord` over the groups and the four branches (base-two order, `Wire.branchEquiv`) of the
lattice kernel `RegevWord.keyWord`.

Codes: the key coins `K` have the tape code `Sample.branchGrid k (bitsCode (kcSize k))`; the
output `S.Keys = G × A → P.Key` has `keysCode k`, the keys curried by group then branch (as the
mask code `Sample.maskCode`).
-/
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1600000
set_option synthInstance.maxSize 4096

namespace QromOT.BatchOT.Grouped.Lattice.Certified.SimReadsAux
open Cslib Cslib.Quantum Cslib.Crypto Cslib.Probability
open Cslib.Crypto.Protocols.UC Cslib.Crypto.Protocols.UC.Quantum
open Turing.MultiTapeTM ComputableInPolyTime
open QromOT.BatchOTq QromOT.BatchOT.Grouped.Shape QromOT.BatchOT.Grouped.Shape.Encoding
open QromOT.BatchOT.Global.SimQPT (WordStage)
open QromOT.BatchOT.Global.CertifiedNetworkPorts (word)
open QromOT.BatchOT.Global.CertifiedPartyUniform (width_pi)
open FS.Growing FourWay
open FourWay.LayoutKernel (blockWord blockWord_ppt block_pi)
open FourWay.RegevWord (keyWord keyWord_ppt keyWord_exact)
open BodyAux (aBlock aBlock_exact matrixGather pi_flatMap loop_ppt)

/-- **The code of the public keys**: curried by group, then the four branches. -/
def keysCode (k : ℕ) : BitCode (shape k).Keys :=
  ((Wire.branches (batch k).keyCode).pi (n k)).transfer (Equiv.curry _ _ _)

/-- The code of the key coins (the tape field `keys`). -/
abbrev coinsCode (k : ℕ) : BitCode ((shape k).G → (shape k).A → (batch k).KeyCoins) :=
  Sample.branchGrid k (bitsCode (kcSize k))

theorem width_keysCode : ComputableInPolyTime (fun k => (keysCode k).width) encUnary encUnary :=
  width_pi (Wire.width_branches (Wire.width_bits keySize_ppt)) n_ppt

theorem full_keysCode (k : ℕ) : Wire.Full (keysCode k) :=
  Wire.full_transfer _ (Wire.full_pi (Wire.full_branches (Wire.full_bits _)) _)

/-- **The publication is the matrix reads followed by the key computation.** -/
theorem publicKeys_eq (k : ℕ) (K : (shape k).G → (shape k).A → (batch k).KeyCoins) :
    Reads.publicKeys K = (fun A : Fin (n k) → (batch k).RowPub =>
        (fun p => (batch k).pubKey (A p.1) (K p.1 p.2) : (shape k).Keys)) <$>
      Reads.gather (shape k).enumG (fun x : (shape k).G => Reads.fetch (shape k) .matrix x) :=
  (bind_pure_comp _ _)

/-! ### The key loop -/

/-- The key coins of group `j` and branch position `t`. -/
def cBlock (k : ℕ) (cw : List Bool) (j t : ℕ) : List Bool :=
  blockWord (bitsCode (kcSize k)).width t (blockWord (Wire.branches (bitsCode (kcSize k))).width j cw)

/-- The keys, group by group and branch by branch. -/
def keysWord (k : ℕ) (aw cw : List Bool) : List Bool :=
  (List.range (n k)).flatMap fun j => (List.range (2 ^ 2)).flatMap fun t =>
    keyWord k (aBlock k aw j) (cBlock k cw j t)

theorem cBlock_exact (k : ℕ) (K : (shape k).G → (shape k).A → (batch k).KeyCoins) (j : Fin (n k))
    (t : Fin (2 ^ 2)) :
    cBlock k (word (coinsCode k) K) j t = word (bitsCode (kcSize k)) (K j (Wire.branchEquiv.symm t)) := by
  unfold cBlock
  have h1 : blockWord (Wire.branches (bitsCode (kcSize k))).width j.val
      (word ((Wire.branches (bitsCode (kcSize k))).pi (n k)) K) =
      word (Wire.branches (bitsCode (kcSize k))) (K j) := block_pi _ K j
  have h2 : word (Wire.branches (bitsCode (kcSize k))) (K j) =
      word ((bitsCode (kcSize k)).pi (2 ^ 2)) (fun t => K j (Wire.branchEquiv.symm t)) := rfl
  change blockWord _ t.val (blockWord _ j.val
    (word ((Wire.branches (bitsCode (kcSize k))).pi (n k)) K)) = _
  rw [h1, h2]
  exact block_pi _ _ t

theorem keysWord_exact (k : ℕ) (A : Fin (n k) → (batch k).RowPub)
    (K : (shape k).G → (shape k).A → (batch k).KeyCoins) :
    keysWord k (word (matrixGather k) A) (word (coinsCode k) K) =
      word (keysCode k) (fun p => (batch k).pubKey (A p.1) (K p.1 p.2) : (shape k).Keys) := by
  unfold keysWord
  change _ = word ((Wire.branches (batch k).keyCode).pi (n k))
    (fun g a => (batch k).pubKey (A g) (K g a))
  refine pi_flatMap (Wire.branches (batch k).keyCode) _ _ fun j => ?_
  change _ = word (((batch k).keyCode).pi (2 ^ 2))
    (fun t => (batch k).pubKey (A j) (K j (Wire.branchEquiv.symm t)))
  refine pi_flatMap (batch k).keyCode _ _ fun t => ?_
  rw [aBlock_exact, cBlock_exact]
  exact keyWord_exact k (A j) (K j (Wire.branchEquiv.symm t))

theorem keysWord_ppt {I : Type} {e : I ↪ List Bool} {k : I → ℕ} {aw cw : I → List Bool}
    (hk : ComputableInPolyTime k e encUnary) (haw : ComputableInPolyTime aw e encBits)
    (hcw : ComputableInPolyTime cw e encBits) :
    ComputableInPolyTime (fun x => keysWord (k x) (aw x) (cw x)) e encBits := by
  have p₁ := ComputableInPolyTime.fst e encUnary
  have p₂ := p₁.comp (ComputableInPolyTime.fst (encProd e encUnary) encUnary)
  have j₂ := (ComputableInPolyTime.snd e encUnary).comp
    (ComputableInPolyTime.fst (encProd e encUnary) encUnary)
  have t₂ := ComputableInPolyTime.snd (encProd e encUnary) encUnary
  have hk₂ := hk.comp p₂
  have wA : ComputableInPolyTime (fun k => (answerCode k .matrix).width) encUnary encUnary :=
    answerWidth .matrix
  have wC : ComputableInPolyTime (fun k => (bitsCode (kcSize k)).width) encUnary encUnary :=
    Wire.width_bits kcSize_ppt
  have wB : ComputableInPolyTime (fun k => (Wire.branches (bitsCode (kcSize k))).width)
      encUnary encUnary := Wire.width_branches (Wire.width_bits kcSize_ppt)
  have hA := blockWord_ppt (wA.comp hk₂) j₂ (haw.comp p₂)
  have hC := blockWord_ppt (wC.comp hk₂) t₂ (blockWord_ppt (wB.comp hk₂) j₂ (hcw.comp p₂))
  exact loop_ppt (f := fun p : I × ℕ => (List.range (2 ^ 2)).flatMap fun t =>
      keyWord (k p.1) (aBlock (k p.1) (aw p.1) p.2) (cBlock (k p.1) (cw p.1) p.2 t)) (n_ppt.comp hk)
    (loop_ppt (f := fun q : (I × ℕ) × ℕ =>
        keyWord (k q.1.1) (aBlock (k q.1.1) (aw q.1.1) q.1.2) (cBlock (k q.1.1) (cw q.1.1) q.1.2 q.2))
      (const _) (keyWord_ppt hk₂ hA hC))

end QromOT.BatchOT.Grouped.Lattice.Certified.SimReadsAux
