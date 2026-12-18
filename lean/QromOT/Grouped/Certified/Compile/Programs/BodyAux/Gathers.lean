import QromOT.Grouped.Certified.Compile.Programs.BodyAux.Key
import QromOT.Grouped.Certified.Compile.Programs.BodyAux.Final

/-! # X1p2a: the three gathers of `makeBody`, and its stages

`Compiled.matrices`, `Compiled.keysAll`, `Compiled.valuesAll` compile the three gathers of
`Reads.makeBody` over any fetcher with the orders; `stage₁`–`stage₃` split the program after each
read, and `bodyVal_ppt` is the polynomial time bound of the returned body.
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

/-! ### Coin-freeness -/

theorem NoSample.makeBody {k : ℕ} (s : (shape k).Sender) (K : (shape k).First) (δ : (batch k).L) :
    NoSample (Reads.makeBody s K δ) :=
  (NoSample.fetch _ _ _).bind fun _ =>
    (NoSample.gather _ fun _ => NoSample.fetch _ _ _).bind fun _ =>
      (NoSample.gather _ fun _ => NoSample.gather _ fun _ => NoSample.key _ _ _).bind fun _ =>
        (NoSample.gather _ fun _ => NoSample.gather _ fun _ => NoSample.prepare _ _ _ _).bind
          fun _ => NoSample.pure _

/-! ### The three gathers, over any fetcher with the orders -/

section Gathers
variable {Op : Type} [DecidableEq Op] {β : Type} {e : β ↪ List Bool} {κ : β → ℕ}
  (G : Fetcher Op e κ) (hG : G.Orders) (hκ : ComputableInPolyTime κ e encUnary)

omit hG in
include hκ in
theorem card_group_ppt :
    ComputableInPolyTime (fun b => Fintype.card (shape (κ b)).G) e encUnary :=
  (n_ppt.comp hκ).of_enc_eq fun b => congrArg encUnary (Fintype.card_fin (n (κ b)))

theorem card_branch_ppt :
    ComputableInPolyTime (fun b => Fintype.card (shape (κ b)).A) e encUnary :=
  (const 4).of_enc_eq fun _ => congrArg encUnary card_digit

theorem full_matrixGather (k : ℕ) : Function.Surjective (matrixGather k).enc :=
  Wire.full_transfer _ (Wire.full_pi (answer_full k .matrix) _)

theorem full_keysGather (k : ℕ) : Function.Surjective (keysGather k).enc :=
  Wire.full_transfer _ (Wire.full_pi (Wire.full_transfer _ (Wire.full_pi (Wire.full_bits _) _)) _)

theorem full_valuesGather (k : ℕ) : Function.Surjective (valuesGather k).enc :=
  Wire.full_transfer _ (Wire.full_pi (Wire.full_transfer _ (Wire.full_pi
    (Wire.full_prod (Wire.full_bits _) (Wire.full_pi (Wire.full_bits _) _)) _)) _)

theorem width_matrixGather :
    ComputableInPolyTime (fun k => (matrixGather k).width) encUnary encUnary :=
  Global.CertifiedPartyUniform.width_pi (answerWidth .matrix)
    (n_ppt.of_enc_eq fun k => congrArg encUnary (Fintype.card_fin (n k)))

theorem width_keysGather :
    ComputableInPolyTime (fun k => (keysGather k).width) encUnary encUnary :=
  Global.CertifiedPartyUniform.width_pi
    (Global.CertifiedPartyUniform.width_pi (Wire.width_bits keySize_ppt) (const _))
    (n_ppt.of_enc_eq fun k => congrArg encUnary (Fintype.card_fin (n k)))

theorem width_valuesGather :
    ComputableInPolyTime (fun k => (valuesGather k).width) encUnary encUnary :=
  Global.CertifiedPartyUniform.width_pi
    (Global.CertifiedPartyUniform.width_pi
      (unary_add' (Wire.width_bits label_ppt)
        (Global.CertifiedPartyUniform.width_pi (Wire.width_bits label_ppt) (const 2))) (const _))
    (n_ppt.of_enc_eq fun k => congrArg encUnary (Fintype.card_fin (n k)))

/-- The matrices of all groups, gathered in the order of `finEnum`. -/
def Compiled.matrices :
    Compiled G (fun b => matrixGather (κ b))
      (fun b => Reads.gather (shape (κ b)).enumG fun x : (shape (κ b)).G =>
        Reads.fetch (shape (κ b)) .matrix x) :=
  Compiled.gather G (ι := fun b => (shape (κ b)).G) (card_group_ppt hκ)
    (fun b => finEnum (n (κ b))) (fun b => hG.fin (n (κ b)))
    (fun b => answerCode (κ b) .matrix) ((answerWidth .matrix).comp hκ)
    (fun b x => Reads.fetch (shape (κ b)) .matrix x) (fun _ _ => NoSample.fetch _ _ _)
    (fun b j => Reads.fetch (shape (κ b)) .matrix (groupAt (κ b) j))
    (fun b j => congrArg (fun x => Reads.fetch (shape (κ b)) .matrix x)
      (finEnum_symm (n (κ b)) (n_pos _) j).symm)
    (Compiled.fetch (G.comap (encProd e encUnary) Prod.fst (ComputableInPolyTime.fst e encUnary))
      (hκ.comp (ComputableInPolyTime.fst e encUnary)) .matrix
      (fun b => groupAt (κ b.1) b.2)
      (groupAt_ppt (hκ.comp (ComputableInPolyTime.fst e encUnary))
        (ComputableInPolyTime.snd e encUnary)))

/-- The keys of all groups and branches, gathered (`finEnum`, then `digitEnum`). -/
def Compiled.keysAll (K : (b : β) → (shape (κ b)).First)
    (hK : ComputableInPolyTime (fun b => word (Wire.first (κ b)) (K b)) e encBits) :
    Compiled G (fun b => keysGather (κ b))
      (fun b => Reads.gather (shape (κ b)).enumG fun x : (shape (κ b)).G =>
        Reads.gather (shape (κ b)).enumA fun x' : (shape (κ b)).A =>
        Reads.key (K b) x x') :=
  have q := (ComputableInPolyTime.fst e encUnary).comp
    (ComputableInPolyTime.fst (encProd e encUnary) encUnary)
  Compiled.gather₂ G (ι := fun b => (shape (κ b)).G) (ι' := fun b => (shape (κ b)).A)
    (card_group_ppt hκ) card_branch_ppt (fun b => finEnum (n (κ b))) (fun _ => digitEnum)
    (fun b => hG.fin (n (κ b))) (fun _ => hG.digit)
    (fun b => (batch (κ b)).keyCode) ((Wire.width_bits keySize_ppt).comp hκ)
    (fun b x x' => Reads.key (K b) x x')
    (fun b j j' => Reads.key (K b) (groupAt (κ b) j) (digitAt j'))
    (fun _ _ _ => NoSample.key _ _ _)
    (fun b j j' => congrArg₂ (fun x y => Reads.key (K b) x y)
      (finEnum_symm (n (κ b)) (n_pos _) j).symm (digitEnum_symm j').symm)
    (Compiled.keyAt (G.comap (encProd (encProd e encUnary) encUnary) (fun b => b.1.1) q)
      (hκ.comp q) (fun b => K b.1.1) (hK.comp q)
      (fun b => groupAt (κ b.1.1) b.1.2)
      (groupAt_ppt (hκ.comp q) ((ComputableInPolyTime.snd e encUnary).comp
        (ComputableInPolyTime.fst (encProd e encUnary) encUnary)))
      (fun b => digitAt b.2) (digitAt_ppt (ComputableInPolyTime.snd (encProd e encUnary) encUnary)))

/-- The prepared pairs of all groups and branches, gathered (`finEnum`, then `digitEnum`). -/
def Compiled.valuesAll (s : (b : β) → (shape (κ b)).Sender)
    (hs : ComputableInPolyTime (fun b => word (sender (κ b)) (s b)) e encBits)
    (δ : (b : β) → (batch (κ b)).L)
    (hδ : ComputableInPolyTime (fun b => word (bitsCode (label (κ b))) (δ b)) e encBits) :
    Compiled G (fun b => valuesGather (κ b))
      (fun b => Reads.gather (shape (κ b)).enumG fun x : (shape (κ b)).G =>
        Reads.gather (shape (κ b)).enumA fun x' : (shape (κ b)).A =>
        Reads.prepare (s b) (δ b) x x') :=
  have q := (ComputableInPolyTime.fst e encUnary).comp
    (ComputableInPolyTime.fst (encProd e encUnary) encUnary)
  Compiled.gather₂ G (ι := fun b => (shape (κ b)).G) (ι' := fun b => (shape (κ b)).A)
    (card_group_ppt hκ) card_branch_ppt (fun b => finEnum (n (κ b))) (fun _ => digitEnum)
    (fun b => hG.fin (n (κ b))) (fun _ => hG.digit)
    (fun b => pairCode (κ b))
    (unary_add' ((Wire.width_bits label_ppt).comp hκ)
      ((Global.CertifiedPartyUniform.width_pi (Wire.width_bits label_ppt) (const 2)).comp hκ))
    (fun b x x' => Reads.prepare (s b) (δ b) x x')
    (fun b j j' => Reads.prepare (s b) (δ b) (groupAt (κ b) j) (digitAt j'))
    (fun _ _ _ => NoSample.prepare _ _ _ _)
    (fun b j j' => congrArg₂ (fun x y => Reads.prepare (s b) (δ b) x y)
      (finEnum_symm (n (κ b)) (n_pos _) j).symm (digitEnum_symm j').symm)
    (Compiled.prepareAt (G.comap (encProd (encProd e encUnary) encUnary) (fun b => b.1.1) q)
      (hκ.comp q) (fun b => s b.1.1) (hs.comp q) (fun b => δ b.1.1) (hδ.comp q)
      (fun b => groupAt (κ b.1.1) b.1.2)
      (groupAt_ppt (hκ.comp q) ((ComputableInPolyTime.snd e encUnary).comp
        (ComputableInPolyTime.fst (encProd e encUnary) encUnary)))
      (fun b => digitAt b.2) (digitAt_ppt (ComputableInPolyTime.snd (encProd e encUnary) encUnary)))

end Gathers

/-! ### `makeBody` in stages -/

namespace BodyAux

/-- The returned body of `Reads.makeBody`. -/
def bodyVal {k : ℕ} (s : (shape k).Sender) (DU : (batch k).SharedPub)
    (A : Fin (n k) → (batch k).RowPub) (K : Fin (n k) → Layout.Digit → (batch k).Key)
    (V : Fin (n k) → Layout.Digit → (batch k).L × (Fin 2 → (batch k).L)) : (shape k).Body :=
  (s.salt, s.offsets 0, s.offsets 1,
    (fun i h => (batch k).encrypt (A i) DU (fun b => K i ((shape k).tail.symm (h, b)))
      (fun b => (V i ((shape k).tail.symm (h, b))).1) s.offsets (s.coins i h)),
    fun i a => (V i a).2)

theorem bodyVal_ppt {I : Type} {e : I ↪ List Bool} {κ : I → ℕ}
    (hκ : ComputableInPolyTime κ e encUnary) (s : (b : I) → (shape (κ b)).Sender)
    (hs : ComputableInPolyTime (fun b => word (sender (κ b)) (s b)) e encBits)
    (DU : (b : I) → (batch (κ b)).SharedPub) (A : (b : I) → Fin (n (κ b)) → (batch (κ b)).RowPub)
    (hA : ComputableInPolyTime (fun b => word (matrixGather (κ b)) (A b)) e encBits)
    (K : (b : I) → Fin (n (κ b)) → Layout.Digit → (batch (κ b)).Key)
    (hK : ComputableInPolyTime (fun b => word (keysGather (κ b)) (K b)) e encBits)
    (V : (b : I) → Fin (n (κ b)) → Layout.Digit → (batch (κ b)).L × (Fin 2 → (batch (κ b)).L))
    (hV : ComputableInPolyTime (fun b => word (valuesGather (κ b)) (V b)) e encBits) :
    ComputableInPolyTime (fun b => word (Wire.body (κ b)) (bodyVal (s b) (DU b) (A b) (K b) (V b)))
      e encBits :=
  (bodyWord_ppt hκ hs hA hK hV).of_enc_eq fun b =>
    congrArg encBits (bodyWord_exact (κ b) (s b) (DU b) (A b) (K b) (V b)).symm

/-- After the keys: gather the prepared pairs and return the body. -/
def stage₃ {k : ℕ} (s : (shape k).Sender) (δ : (batch k).L) (DU : (batch k).SharedPub)
    (A : (shape k).G → (batch k).RowPub) (K : (shape k).G → (shape k).A → (batch k).Key) :
    (shape k).Code (shape k).Body :=
  (Reads.gather (shape k).enumG fun x : (shape k).G =>
    Reads.gather (shape k).enumA fun x' : (shape k).A => Reads.prepare s δ x x') >>=
    fun V => pure (bodyVal s DU A K V)

/-- After the matrices: gather the keys. -/
def stage₂ {k : ℕ} (s : (shape k).Sender) (F : (shape k).First) (δ : (batch k).L)
    (DU : (batch k).SharedPub) (A : (shape k).G → (batch k).RowPub) :
    (shape k).Code (shape k).Body :=
  (Reads.gather (shape k).enumG fun x : (shape k).G =>
    Reads.gather (shape k).enumA fun x' : (shape k).A => Reads.key F x x') >>=
    fun K => stage₃ s δ DU A K

/-- After the shared value: gather the matrices. -/
def stage₁ {k : ℕ} (s : (shape k).Sender) (F : (shape k).First) (δ : (batch k).L)
    (DU : (batch k).SharedPub) : (shape k).Code (shape k).Body :=
  (Reads.gather (shape k).enumG fun x : (shape k).G => Reads.fetch (shape k) .matrix x) >>= fun A =>
    stage₂ s F δ DU A

theorem makeBody_eq {k : ℕ} (s : (shape k).Sender) (F : (shape k).First) (δ : (batch k).L) :
    Reads.makeBody s F δ = Reads.fetch (shape k) .shared () >>= fun DU => stage₁ s F δ DU := rfl

end BodyAux

/-! ### Projections of the extended indices -/

namespace BodyAux

section Lift
variable {α γ : Type} {i : α ↪ List Bool} {o : γ ↪ List Bool} {f : α → γ}
  (hf : ComputableInPolyTime f i o)
include hf

theorem lift₁ : ComputableInPolyTime (fun c : α × List Bool => f c.1) (encProd i encBits) o :=
  hf.comp (ComputableInPolyTime.fst i encBits)

theorem lift₂ : ComputableInPolyTime (fun c : (α × List Bool) × List Bool => f c.1.1)
    (encProd (encProd i encBits) encBits) o :=
  (lift₁ hf).comp (ComputableInPolyTime.fst _ encBits)

theorem lift₃ : ComputableInPolyTime (fun c : ((α × List Bool) × List Bool) × List Bool => f c.1.1.1)
    (encProd (encProd (encProd i encBits) encBits) encBits) o :=
  (lift₂ hf).comp (ComputableInPolyTime.fst _ encBits)

theorem lift₄ : ComputableInPolyTime
    (fun c : (((α × List Bool) × List Bool) × List Bool) × List Bool => f c.1.1.1.1)
    (encProd (encProd (encProd (encProd i encBits) encBits) encBits) encBits) o :=
  (lift₃ hf).comp (ComputableInPolyTime.fst _ encBits)

end Lift

/-- Composition, stated pointwise (so that a lambda `g` is beta-reduced on instantiation). -/
theorem ppt_comp {α β γ : Type} {i : α ↪ List Bool} {m : β ↪ List Bool} {o : γ ↪ List Bool}
    {g : β → γ} {f : α → β} (hg : ComputableInPolyTime g m o) (hf : ComputableInPolyTime f i m) :
    ComputableInPolyTime (fun x => g (f x)) i o :=
  hg.comp hf

end BodyAux

end QromOT.BatchOT.Grouped.Lattice.Certified
