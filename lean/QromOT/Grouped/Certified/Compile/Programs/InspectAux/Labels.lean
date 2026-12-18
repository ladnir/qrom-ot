import QromOT.Grouped.Certified.Compile.Programs.Check
import QromOT.Grouped.Certified.Compile.Programs.InspectAux.Branch

/-! # X1s2: `allLabels` compiled

`Reads.allLabels K r d R` (`Grouped/Inspect.lean`) reads the body digest, the challenge seed, the
tweak and the decryption share, then gathers the decryption of every group under every branch
(`finEnum`, then `digitEnum`) with the switched receiver tape `branch K r (fun _ => a)`, and
returns `fun i a j => y i a j + S.bits a j • tweak γ`.

* `lStage₁`–`lStage₄`: the program after each fetch (`allLabels_eq`, by `rfl`);
* `Compiled.labelsCore`: the gather of gathers (`Compiled.gather₂` of `Compiled.decrypt` at the
  switched tape `InspectAux.branchRcvW`) and the tweak (`InspectAux.tweakCube`);
* `Compiled.allLabels`: the four fetches (`CheckAux.fetchThen`), then `labelsCore`.

The output code is `InspectAux.cubeCode` (group, then the four branches in base-two order).
-/
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxRecDepth 8192
set_option maxHeartbeats 1600000
set_option synthInstance.maxSize 4096

namespace QromOT.BatchOT.Grouped.Lattice.Certified
open Cslib Cslib.Quantum Cslib.Crypto Cslib.Probability
open Cslib.Crypto.Protocols.UC Cslib.Crypto.Protocols.UC.Quantum
open Turing.MultiTapeTM ComputableInPolyTime
open QromOT.BatchOTq QromOT.BatchOT.Grouped.Shape QromOT.BatchOT.Grouped.Shape.Encoding
open QromOT.BatchOT.Global.CertifiedNetworkPorts (word)
open QromOT.BatchOT.Global.CertifiedPartyUniform (length_word word_prod width_pi)
open FS.Growing FourWay
open InspectAux (cubeCode branchRcvW branchRcvW_ppt branchRcvW_exact constW constW_ppt
  constW_exact tweakCube tweakCube_ppt tweakCube_exact gather_cube)
open CheckAux (fetchThen ext ext_orders answer_ppt fullDec unit_word response_body)

namespace InspectAux

/-! ### `allLabels` after each fetch -/

/-- After the `.shared` read: the gather of gathers and the tweak. -/
def lStage4 {k : ℕ} (K : (shape k).G → (shape k).A → (batch k).KeyCoins) (r : (shape k).Receiver)
    (R : (shape k).Response) (γ : (batch k).TweakVal) (DU : (batch k).SharedPub) :
    (shape k).Code ((shape k).G → (shape k).A → (shape k).I → (batch k).L) :=
  Reads.gather (shape k).enumG (fun i => Reads.gather (shape k).enumA fun a =>
      Reads.decrypt (branch K r (fun _ => a)) R.1 DU i) >>= fun y =>
    pure fun i a j => y i a j + (shape k).bits a j • (batch k).tweak γ

/-- After the `.tweak` read. -/
def lStage3 {k : ℕ} (K : (shape k).G → (shape k).A → (batch k).KeyCoins) (r : (shape k).Receiver)
    (R : (shape k).Response) (γ : (batch k).TweakVal) :
    (shape k).Code ((shape k).G → (shape k).A → (shape k).I → (batch k).L) :=
  Reads.fetch (shape k) .shared () >>= lStage4 K r R γ

/-- After the `.challenge` read. -/
def lStage2 {k : ℕ} (K : (shape k).G → (shape k).A → (batch k).KeyCoins) (r : (shape k).Receiver)
    (R : (shape k).Response) (ρ : (batch k).Seed) :
    (shape k).Code ((shape k).G → (shape k).A → (shape k).I → (batch k).L) :=
  Reads.fetch (shape k) .tweak ρ >>= lStage3 K r R

/-- After the `.bind` read. -/
def lStage1 {k : ℕ} (K : (shape k).G → (shape k).A → (batch k).KeyCoins) (r : (shape k).Receiver)
    (d : BitVec (batch k).wb) (R : (shape k).Response) (h : BitVec (batch k).wb) :
    (shape k).Code ((shape k).G → (shape k).A → (shape k).I → (batch k).L) :=
  Reads.fetch (shape k) .challenge (d, h) >>= lStage2 K r R

/-- **`allLabels` unfolded**: the four fetches, then `lStage4`. -/
theorem allLabels_eq {k : ℕ} (K : (shape k).G → (shape k).A → (batch k).KeyCoins)
    (r : (shape k).Receiver) (d : BitVec (batch k).wb) (R : (shape k).Response) :
    Reads.allLabels K r d R = Reads.fetch (shape k) .bind R.1 >>= lStage1 K r d R := rfl

end InspectAux

open InspectAux

section Programs
variable {Op : Type} [DecidableEq Op] {β : Type} {e : β ↪ List Bool} {κ : β → ℕ}

/-- **The decryptions under every branch and the tweak, compiled.** -/
def Compiled.labelsCore (F : Fetcher Op e κ) (hF : F.Orders)
    (hκ : ComputableInPolyTime κ e encUnary)
    (K : (b : β) → (shape (κ b)).G → (shape (κ b)).A → (batch (κ b)).KeyCoins)
    (hK : ComputableInPolyTime (fun b => word (SimReadsAux.coinsCode (κ b)) (K b)) e encBits)
    (r : (b : β) → (shape (κ b)).Receiver)
    (hr : ComputableInPolyTime (fun b => word (State.receiver (κ b)) (r b)) e encBits)
    (R : (b : β) → (shape (κ b)).Response)
    (hR : ComputableInPolyTime (fun b => word (Wire.response (κ b)) (R b)) e encBits)
    (γ : (b : β) → (batch (κ b)).TweakVal)
    (hγ : ComputableInPolyTime (fun b => word (answerCode (κ b) .tweak) (γ b)) e encBits)
    (DU : (b : β) → (batch (κ b)).SharedPub) :
    Compiled F (fun b => cubeCode (κ b)) (fun b => lStage4 (K b) (r b) (R b) (γ b) (DU b)) :=
  have q := (ComputableInPolyTime.fst e encUnary).comp
    (ComputableInPolyTime.fst (encProd e encUnary) encUnary)
  have j₂ := (ComputableInPolyTime.snd e encUnary).comp
    (ComputableInPolyTime.fst (encProd e encUnary) encUnary)
  have t₂ := ComputableInPolyTime.snd (encProd e encUnary) encUnary
  have hL : ComputableInPolyTime (fun b => word (Wire.body (κ b)) (R b).1) e encBits :=
    (bitsTakeWithInput hR (Wire.width_body.comp hκ)).of_enc_eq fun b =>
      congrArg encBits (response_body _ _).symm
  have hq := hκ.comp q
  have hb : ComputableInPolyTime (fun c : (β × ℕ) × ℕ => word (State.receiver (κ c.1.1))
      (branch (K c.1.1) (r c.1.1) (fun _ => BodyAux.digitAt c.2))) _ encBits :=
    (branchRcvW_ppt hq (hr.comp q) (hK.comp q)
      (constW_ppt (n_ppt.comp hq) (BodyAux.digitAt_ppt t₂))).of_enc_eq fun c => congrArg encBits (by
        simp only [Function.comp_apply]
        rw [constW_exact, branchRcvW_exact]
        rfl)
  have f₁ := ComputableInPolyTime.fst e encBits
  Compiled.ofEq F (Compiled.map F
    (Compiled.gather₂ F (ι := fun b => (shape (κ b)).G) (ι' := fun b => (shape (κ b)).A)
      (card_group_ppt hκ) card_branch_ppt (fun b => finEnum (n (κ b))) (fun _ => digitEnum)
      (fun b => hF.fin (n (κ b))) (fun _ => hF.digit)
      (fun b => (batch (κ b)).labCode.pi 2)
      ((width_pi (Wire.width_bits label_ppt) (const 2)).comp hκ)
      (fun b x x' => Reads.decrypt (branch (K b) (r b) (fun _ => x')) (R b).1 (DU b) x)
      (fun b j j' => Reads.decrypt (branch (K b) (r b) (fun _ => BodyAux.digitAt j')) (R b).1 (DU b)
        (CheckAux.groupAt (κ b) j))
      (fun _ _ _ => CheckAux.NoSample.decrypt _ _ _ _)
      (fun b j j' => congrArg₂ (fun x y => Reads.decrypt (branch (K b) (r b) (fun _ => y)) (R b).1
          (DU b) x)
        (CheckAux.finEnum_symm (n (κ b)) (CheckAux.n_pos _) j).symm (BodyAux.digitEnum_symm j').symm)
      (Compiled.decrypt (F.comap (encProd (encProd e encUnary) encUnary) (fun c => c.1.1) q) hq
        (fun c => branch (K c.1.1) (r c.1.1) (fun _ => BodyAux.digitAt c.2)) hb
        (fun c => (R c.1.1).1) (hL.comp q) (fun c => DU c.1.1)
        (fun c => CheckAux.groupAt (κ c.1.1) c.1.2) (CheckAux.groupAt_ppt hq j₂)))
    (fun b y i a j => y i a j + (shape (κ b)).bits a j • (batch (κ b)).tweak (γ b))
    (fun x => tweakCube (κ x.1) x.2 (word (answerCode (κ x.1) .tweak) (γ x.1)))
    (tweakCube_ppt (hκ.comp f₁) (ComputableInPolyTime.snd e encBits) (hγ.comp f₁))
    fun b y => (congrArg (fun w => tweakCube (κ b) w (word (answerCode (κ b) .tweak) (γ b)))
      (gather_cube (κ b) y)).trans (tweakCube_exact (κ b) y (γ b)))
    fun b => by
      simp only [lStage4, map_eq_bind_pure_comp]
      rfl

/-- **X1s2: `Reads.allLabels` compiled**, for every fetcher with the canonical gather orders. -/
def Compiled.allLabels (F : Fetcher Op e κ) (hF : F.Orders)
    (hκ : ComputableInPolyTime κ e encUnary)
    (K : (b : β) → (shape (κ b)).G → (shape (κ b)).A → (batch (κ b)).KeyCoins)
    (hK : ComputableInPolyTime (fun b => word (SimReadsAux.coinsCode (κ b)) (K b)) e encBits)
    (r : (b : β) → (shape (κ b)).Receiver)
    (hr : ComputableInPolyTime (fun b => word (State.receiver (κ b)) (r b)) e encBits)
    (d : (b : β) → BitVec (batch (κ b)).wb)
    (hd : ComputableInPolyTime (fun b => word (bvCode (batch (κ b)).wb) (d b)) e encBits)
    (R : (b : β) → (shape (κ b)).Response)
    (hR : ComputableInPolyTime (fun b => word (Wire.response (κ b)) (R b)) e encBits) :
    Compiled F (fun b => cubeCode (κ b)) (fun b => Reads.allLabels (K b) (r b) (d b) (R b)) :=
  have p₁ := ComputableInPolyTime.fst e encBits
  have p₂ := ComputableInPolyTime.fst (encProd e encBits) encBits
  have p₃ := ComputableInPolyTime.fst (encProd (encProd e encBits) encBits) encBits
  have p₄ := ComputableInPolyTime.fst
    (encProd (encProd (encProd e encBits) encBits) encBits) encBits
  have q₂ := p₁.comp p₂
  have q₃ := q₂.comp p₃
  have q₄ := q₃.comp p₄
  have hρ := answer_ppt (hκ.comp p₁) .challenge
  Compiled.ofEq F
    (fetchThen F hκ .bind (fun b => (R b).1)
      ((bitsTakeWithInput hR (Wire.width_body.comp hκ)).of_enc_eq fun _ =>
        congrArg encBits (response_body _ _).symm)
      (fun b h => lStage1 (K b) (r b) (d b) (R b) h)
      (fetchThen (ext F) (hκ.comp p₁) .challenge
        (fun c => (d c.1, fullDec (answerCode (κ c.1) .bind) (answer_full (κ c.1) .bind) c.2))
        ((bitsAppend (hd.comp p₁) (answer_ppt hκ .bind)).of_enc_eq fun _ =>
          congrArg encBits (word_prod _ _ _))
        (fun c ρ => lStage2 (K c.1) (r c.1) (R c.1) ρ)
        (fetchThen (ext (ext F)) (hκ.comp q₂) .tweak
          (fun c => fullDec (answerCode (κ c.1.1) .challenge) (answer_full (κ c.1.1) .challenge) c.2)
          hρ
          (fun c γ => lStage3 (K c.1.1) (r c.1.1) (R c.1.1) γ)
          (fetchThen (ext (ext (ext F))) (hκ.comp q₃) .shared (fun _ => ())
            ((ComputableInPolyTime.const ([] : List Bool)).of_enc_eq fun _ =>
              congrArg encBits (unit_word _ ()))
            (fun c DU => lStage4 (K c.1.1.1) (r c.1.1.1) (R c.1.1.1)
              (fullDec (answerCode (κ c.1.1.1) .tweak) (answer_full (κ c.1.1.1) .tweak) c.2) DU)
            (Compiled.labelsCore (ext (ext (ext (ext F))))
              (ext_orders (ext_orders (ext_orders (ext_orders hF))))
              (hκ.comp q₄) (fun c => K c.1.1.1.1) (hK.comp q₄) (fun c => r c.1.1.1.1) (hr.comp q₄)
              (fun c => R c.1.1.1.1) (hR.comp q₄)
              (fun c => fullDec (answerCode (κ c.1.1.1.1) .tweak)
                (answer_full (κ c.1.1.1.1) .tweak) c.1.2)
              ((answer_ppt (hκ.comp q₂) .tweak).comp p₄)
              (fun c => fullDec (answerCode (κ c.1.1.1.1) .shared)
                (answer_full (κ c.1.1.1.1) .shared) c.2))))))
    fun b => (allLabels_eq (K b) (r b) (d b) (R b)).symm

end Programs

end QromOT.BatchOT.Grouped.Lattice.Certified
