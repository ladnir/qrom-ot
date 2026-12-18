import QromOT.Grouped.Certified.Compile.Programs.CheckAux.Labels

/-! # X1p3: the two gathers of `check`, compiled

`check` reads five values (`.bind`, `.challenge`, `.tweak`, `.check`, `.shared`) and then runs
`coreProg`: the decryption gather over the groups (`Compiled.decrypt` at each position), then
`tailProg`: the tag gather over the checks and the verdict.

* `Compiled.checkTail`: `tailProg` for any fetcher with the orders, the receiver tape, the
  response, the seed, the tweak and check answers and the decrypted label pairs given by
  polynomial-time words.
* `Compiled.checkCore`: `coreProg`, the decryption gather followed by `checkTail` over the index
  extended by the gathered word.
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
open QromOT.BatchOT.Global.SimQPT (WordStage)
open QromOT.BatchOT.Global.CertifiedNetworkPorts (word)
open QromOT.BatchOT.Global.CertifiedNetworkCodecs (option)
open QromOT.BatchOT.Global.CertifiedPartyUniform (width_pi)
open FS.Growing FourWay
open FourWay.LinearWord (labelsCode)

namespace CheckAux

/-! ### The read programs after the five fetches -/

/-- The tag gather and the verdict, after the decryption gather. -/
def tailProg {k : ℕ} (r : (shape k).Receiver) (R : (shape k).Response) (ρ : (batch k).Seed)
    (v : (batch k).TweakVal) (A : (batch k).CheckVal)
    (y : (shape k).G → (shape k).I → (batch k).L) :
    (shape k).Code (Option ((batch k).Row → (batch k).L)) :=
  Reads.gather (shape k).enumCheck (fun j : (batch k).Check => Reads.fetch (shape k) .tag
      (R.1.1, ρ, j, (batch k).π (zOf A (xOf r y v) j), zOf A (xOf r y v) j)) >>= fun expected =>
    pure (verdict R (xOf r y v) A expected)

/-- The decryption gather, then `tailProg`. -/
def coreProg {k : ℕ} (r : (shape k).Receiver) (R : (shape k).Response) (ρ : (batch k).Seed)
    (v : (batch k).TweakVal) (A : (batch k).CheckVal) (DU : (batch k).SharedPub) :
    (shape k).Code (Option ((batch k).Row → (batch k).L)) :=
  Reads.gather (shape k).enumG (Reads.decrypt r R.1 DU) >>= fun y => tailProg r R ρ v A y

theorem NoSample.tailProg {k : ℕ} (r : (shape k).Receiver) (R : (shape k).Response)
    (ρ : (batch k).Seed) (v : (batch k).TweakVal) (A : (batch k).CheckVal)
    (y : (shape k).G → (shape k).I → (batch k).L) : NoSample (tailProg r R ρ v A y) :=
  (NoSample.gather _ fun _ => NoSample.fetch _ _ _).bind fun _ => NoSample.pure _

theorem NoSample.coreProg {k : ℕ} (r : (shape k).Receiver) (R : (shape k).Response)
    (ρ : (batch k).Seed) (v : (batch k).TweakVal) (A : (batch k).CheckVal)
    (DU : (batch k).SharedPub) : NoSample (coreProg r R ρ v A DU) :=
  (NoSample.gather _ fun _ => NoSample.decrypt _ _ _ _).bind fun _ => NoSample.tailProg _ _ _ _ _ _

/-- The gathered label pairs: the code of the decryption gather. -/
abbrev pairsCode (k : ℕ) : BitCode (Fin (n k) → Fin 2 → (batch k).L) :=
  (((batch k).labCode.pi 2).pi (Fintype.card (Fin (n k)))).transfer
    (Equiv.arrowCongr (finEnum (n k)) (Equiv.refl _))

theorem pairsCode_full (k : ℕ) : Function.Surjective (pairsCode k).enc :=
  Wire.full_transfer _ (Wire.full_pi (Wire.full_pi (Wire.full_bits _) _) _)

theorem pairsCode_width : ComputableInPolyTime (fun k => (pairsCode k).width) encUnary encUnary :=
  (width_pi (width_pi (Wire.width_bits label_ppt) (const 2)) n_ppt).of_enc_eq fun k => by
    simp only [BitCode.transfer_width, BitCode.pi_width, Fintype.card_fin]
    rfl

end CheckAux

/-! ### Compiled forms -/

section Compiled
open CheckAux
variable {Op : Type} [DecidableEq Op] {β : Type} {e : β ↪ List Bool} {κ : β → ℕ}

/-- **The tag gather and the verdict of `check`, compiled.** -/
def Compiled.checkTail (F : Fetcher Op e κ) (hF : F.Orders)
    (hκ : ComputableInPolyTime κ e encUnary)
    (r : (b : β) → (shape (κ b)).Receiver)
    (hr : ComputableInPolyTime (fun b => word (State.receiver (κ b)) (r b)) e encBits)
    (R : (b : β) → (shape (κ b)).Response)
    (hR : ComputableInPolyTime (fun b => word (Wire.response (κ b)) (R b)) e encBits)
    (ρ : (b : β) → (batch (κ b)).Seed)
    (hρ : ComputableInPolyTime (fun b => word (answerCode (κ b) .challenge) (ρ b)) e encBits)
    (v : (b : β) → (batch (κ b)).TweakVal)
    (hv : ComputableInPolyTime (fun b => word (answerCode (κ b) .tweak) (v b)) e encBits)
    (A : (b : β) → (batch (κ b)).CheckVal)
    (hA : ComputableInPolyTime (fun b => word (answerCode (κ b) .check) (A b)) e encBits)
    (y : (b : β) → (shape (κ b)).G → (shape (κ b)).I → (batch (κ b)).L)
    (hy : ComputableInPolyTime (fun b => word (((batch (κ b)).labCode.pi 2).pi (n (κ b))) (y b))
      e encBits) :
    Compiled F (fun b => option (labelsCode (κ b)))
      (fun b => tailProg (r b) (R b) (ρ b) (v b) (A b) (y b)) :=
  have f₁ := ComputableInPolyTime.fst e encUnary
  have hx := xWord_ppt hκ hr hy hv
  have hxe : ∀ b, xWord (κ b) (word (State.receiver (κ b)) (r b))
      (word (((batch (κ b)).labCode.pi 2).pi (n (κ b))) (y b)) (word (answerCode (κ b) .tweak) (v b)) =
        word (labelsCode (κ b)) (xOf (r b) (y b) (v b)) := fun b => xWord_exact _ _ _ _
  Compiled.ofEq F (Compiled.map F
    (Compiled.gather F (by simpa only [Fintype.card_fin, Function.comp_def] using Wire.count_ppt.comp hκ)
      (ι := fun b => Fin (count (κ b)))
      (fun b => finEnum (count (κ b))) (fun b => hF.fin (count (κ b)))
      (fun b => answerCode (κ b) .tag) ((answerWidth .tag).comp hκ)
      (fun b (j : Fin (count (κ b))) => Reads.fetch (shape (κ b)) .tag ((R b).1.1, ρ b, j,
        (batch (κ b)).π (zOf (A b) (xOf (r b) (y b) (v b)) j), zOf (A b) (xOf (r b) (y b) (v b)) j))
      (fun _ _ => NoSample.fetch _ _ _)
      (fun b j => Reads.fetch (shape (κ b)) .tag ((R b).1.1, ρ b, checkAt (κ b) j,
        (batch (κ b)).π (zOf (A b) (xOf (r b) (y b) (v b)) (checkAt (κ b) j)),
        zOf (A b) (xOf (r b) (y b) (v b)) (checkAt (κ b) j)))
      (fun b j => by rw [finEnum_symm _ (count_pos _)]; rfl)
      (Compiled.fetch (F.comap (encProd e encUnary) Prod.fst (ComputableInPolyTime.fst e encUnary))
        (hκ.comp f₁) .tag _
        ((tagInWord_ppt (hκ.comp f₁) (hR.comp f₁) (hρ.comp f₁) (hA.comp f₁) (hx.comp f₁)
          (checkAt_ppt (hκ.comp f₁) (ComputableInPolyTime.snd e encUnary))).of_enc_eq fun c => by
            have h := tagInWord_exact (κ c.1) (R c.1) (ρ c.1) (A c.1) (xOf (r c.1) (y c.1) (v c.1))
              (checkAt (κ c.1) c.2)
            rw [← hxe c.1] at h
            exact congrArg encBits h.symm)))
    (fun b ex => verdict (R b) (xOf (r b) (y b) (v b)) (A b) ex)
    (fun q => verdictWord (κ q.1) (word (Wire.response (κ q.1)) (R q.1))
      (word (answerCode (κ q.1) .check) (A q.1))
      (xWord (κ q.1) (word (State.receiver (κ q.1)) (r q.1))
        (word (((batch (κ q.1)).labCode.pi 2).pi (n (κ q.1))) (y q.1))
        (word (answerCode (κ q.1) .tweak) (v q.1))) q.2)
    (verdictWord_ppt (hκ.comp (ComputableInPolyTime.fst e encBits))
      (hR.comp (ComputableInPolyTime.fst e encBits)) (hA.comp (ComputableInPolyTime.fst e encBits))
      (hx.comp (ComputableInPolyTime.fst e encBits)) (ComputableInPolyTime.snd e encBits))
    fun b ex => by
      change verdictWord _ _ _ _ (word (((answerCode (κ b) .tag).pi
        (Fintype.card (Fin (count (κ b))))).transfer _) ex) = _
      rw [gather_word, hxe b]
      exact verdictWord_exact _ _ _ _ ex)
    fun b => by
      simp only [tailProg, map_eq_bind_pure_comp]
      rfl

/-- **The decryption gather and the rest of `check`, compiled.** -/
def Compiled.checkCore (F : Fetcher Op e κ) (hF : F.Orders)
    (hκ : ComputableInPolyTime κ e encUnary)
    (r : (b : β) → (shape (κ b)).Receiver)
    (hr : ComputableInPolyTime (fun b => word (State.receiver (κ b)) (r b)) e encBits)
    (R : (b : β) → (shape (κ b)).Response)
    (hR : ComputableInPolyTime (fun b => word (Wire.response (κ b)) (R b)) e encBits)
    (ρ : (b : β) → (batch (κ b)).Seed)
    (hρ : ComputableInPolyTime (fun b => word (answerCode (κ b) .challenge) (ρ b)) e encBits)
    (v : (b : β) → (batch (κ b)).TweakVal)
    (hv : ComputableInPolyTime (fun b => word (answerCode (κ b) .tweak) (v b)) e encBits)
    (A : (b : β) → (batch (κ b)).CheckVal)
    (hA : ComputableInPolyTime (fun b => word (answerCode (κ b) .check) (A b)) e encBits)
    (DU : (b : β) → (batch (κ b)).SharedPub) :
    Compiled F (fun b => option (labelsCode (κ b)))
      (fun b => coreProg (r b) (R b) (ρ b) (v b) (A b) (DU b)) :=
  have f₁ := ComputableInPolyTime.fst e encUnary
  have g₁ := ComputableInPolyTime.fst e encBits
  have hL : ComputableInPolyTime (fun b => word (Wire.body (κ b)) (R b).1) e encBits :=
    (bitsTakeWithInput hR (Wire.width_body.comp hκ)).of_enc_eq fun b =>
      congrArg encBits (response_body _ _).symm
  bindD F
    (Compiled.gather F (by simpa only [Fintype.card_fin, Function.comp_def] using n_ppt.comp hκ)
      (ι := fun b => Fin (n (κ b)))
      (fun b => finEnum (n (κ b))) (fun b => hF.fin (n (κ b)))
      (fun b => (batch (κ b)).labCode.pi 2) ((width_pi (Wire.width_bits label_ppt) (const 2)).comp hκ)
      (fun b (i : Fin (n (κ b))) => Reads.decrypt (r b) (R b).1 (DU b) i)
      (fun _ _ => NoSample.decrypt _ _ _ _)
      (fun b j => Reads.decrypt (r b) (R b).1 (DU b) (groupAt (κ b) j))
      (fun b j => by rw [finEnum_symm _ (n_pos _)]; rfl)
      (Compiled.decrypt (F.comap (encProd e encUnary) Prod.fst f₁) (hκ.comp f₁)
        (fun c => r c.1) (hr.comp f₁) (fun c => (R c.1).1) (hL.comp f₁) (fun c => DU c.1)
        (fun c => groupAt (κ c.1) c.2) (groupAt_ppt (hκ.comp f₁) (ComputableInPolyTime.snd e encUnary))))
    (fun b => pairsCode_full (κ b))
    (fun b y => tailProg (r b) (R b) (ρ b) (v b) (A b) y)
    (Compiled.checkTail (ext F) (ext_orders hF) (hκ.comp g₁) (fun c => r c.1) (hr.comp g₁)
      (fun c => R c.1) (hR.comp g₁) (fun c => ρ c.1) (hρ.comp g₁) (fun c => v c.1) (hv.comp g₁)
      (fun c => A c.1) (hA.comp g₁)
      (fun c => fullDec (pairsCode (κ c.1)) (pairsCode_full (κ c.1)) c.2)
      ((fullDec_ppt (fun b => pairsCode (κ b)) (fun b => pairsCode_full (κ b))
        (pairsCode_width.comp hκ)).of_enc_eq fun c =>
          congrArg encBits (gather_word _ _ _).symm))

end Compiled

end QromOT.BatchOT.Grouped.Lattice.Certified
