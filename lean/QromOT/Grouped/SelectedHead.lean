import QromOT.Grouped.PublicLaw
import QromOT.Grouped.CorruptReceiver
/-! # One selected decryption per group

Only the branch sharing the selected ciphertext head needs a sibling
key. Programming the key addresses does not touch the label pads.
-/
noncomputable section
namespace QromOT.BatchOT.Grouped.Shape.Encoding
open Cslib Cslib.Quantum Cslib.Crypto.Protocols.UC Cslib.Crypto.Protocols.UC.Quantum
open Cslib.Crypto.Protocols.UC.Quantum.ProgrammableRO (State)
open QromOT.BatchOTq
set_option synthInstance.maxSize 2400
set_option maxHeartbeats 600000
variable {P : Params} {S : Shape P}

namespace Decoding
open Finset Cslib.Probability.PMF
open scoped Classical BigOperators
local notation "𝒰" => Cslib.Probability.PMF.uniformOfFintype

open PublicRun (Correct)
open QromOT.BatchOTq.Receiver.Rows
open QromOT.BatchOT.Grouped.Shape.Encoding.Transcript (mean across)

def Formats (P : Params) :=
  ∀ A D k μ o e, P.formatValid (P.encrypt A D k μ o e) = true

def failure {I : Type} (b : I → ZMod 2) (μ : I → ZMod 2 → P.L) (other : I → P.Key)
    (A : I → P.RowPub) (U : P.SharedPub) (D : ZMod 2 → P.Offset)
    (y : I → P.KeyCoins) (x : I → P.EncCoins) : ℝ :=
  if ∃ i, P.dec U (P.secret (y i))
      (P.encrypt (A i) U (fun a => if a = b i then P.pubKey (A i) (y i) else other i)
        (μ i) D (x i)) (b i) (D (b i)) ≠ μ i (b i) then 1 else 0

variable (T : S.Table) (s : S.Sender) (r : S.Receiver) (k : S.First) (z : S.Masks) (K : S.Keys)

def side (b : S.G → S.A) (i : S.G) := (S.tail (b i)).2
def head (b : S.G → S.A) (i : S.G) := (i,(S.tail (b i)).1)
def pos (b : S.G → S.A) (i : S.G) (a : ZMod 2) :=
  S.tail.symm ((S.tail (b i)).1,a)
def messages (b : S.G → S.A) (i : S.G) (a : ZMod 2) :=
  (encode T s s.difference.val i (pos b i a)).1
def sibling (b : S.G → S.A) (K : S.Keys) (i : S.G) :=
  K (i,pos b i (side b i + 1))

theorem selected (i : S.G) :
    pos r.choice i (side r.choice i) = r.choice i := S.tail.symm_apply_apply _

theorem branches (i : S.G) (a : ZMod 2) :
    keys (program k z T (chosen r K (pub T r))) k i (pos r.choice i a) =
      if a = side r.choice i then pub T r i else sibling r.choice K i := by
  rw [keys_program k z T _ (i,pos r.choice i a)]
  change (if pos r.choice i a = r.choice i then pub T r i else K _) = _
  rcases zmod2_eq_or a (side r.choice i) with rfl|rfl
  · rw [selected,ite_eq_left rfl,ite_eq_left rfl]
  · have hn : pos r.choice i (side r.choice i + 1) ≠ r.choice i := by
      intro he
      have e := congrArg (fun a => (S.tail a).2) he
      simp only [pos,Equiv.apply_symm_apply] at e
      exact zmod2_succ_ne _ e
    rw [ite_eq_right hn,ite_eq_right (zmod2_succ_ne _)]
    rfl

def bad (T : S.Table) (s : S.Sender) (r : S.Receiver) : ℝ := if Correct T r s then 0 else 1

def event (b : S.G → S.A) (K : S.Keys) (y : S.G → P.KeyCoins) :=
  failure (P := P) (side b) (messages T s b) (sibling b K) (fun i => T ⟨.matrix,i⟩)
    (T ⟨.shared,()⟩) s.offsets y (Function.uncurry s.coins ∘ head b)

theorem bad_eq (hp : ∀ v : P.Pad, v + v = 0) (hf : Formats P) :
    bad (program k z T (chosen r K (pub T r))) s (restored r k z) =
      event T s r.choice K r.key := by
  let V := program k z T (chosen r K (pub T r))
  have hm (i : S.G) : V ⟨.matrix,i⟩ = T ⟨.matrix,i⟩ :=
    put_other _ _ _ _ (fun _ h => by cases h) (fun _ h => by cases h)
  have hu : V ⟨.shared,()⟩ = T ⟨.shared,()⟩ :=
    put_other _ _ _ _ (fun _ h => by cases h) (fun _ h => by cases h)
  have hv : Shape.pad V = Shape.pad T := funext fun _ => funext fun _ => funext fun _ =>
    put_other _ _ _ _ (fun _ h => by cases h) (fun _ h => by cases h)
  have ho : P.offset (s.offsets 0) (s.offsets 1) = s.offsets := by
    funext a; rcases zmod2_cases a with rfl|rfl <;> simp [Params.offset]
  have ok : valid (body V s k s.difference.val) := fun _ _ => hf ..
  change bad V s _ = _
  unfold bad Correct Decodes
  rw [show first V (restored r k z) = k from first_program r hp T k z K,and_iff_left ok]
  unfold event failure
  have he (i) : (fun a => keys V k i (pos r.choice i a)) =
      fun a => if a = side r.choice i then pub T r i else sibling r.choice K i :=
    funext (branches T r k z K i)
  have hv' : encode V s = encode T s := by unfold encode; rw [hv]
  have hd (i) : plain V (body V s k s.difference.val) i (r.choice i) (P.secret (r.key i)) =
      P.dec (T ⟨.shared,()⟩) (P.secret (r.key i))
        (P.encrypt (T ⟨.matrix,i⟩) (T ⟨.shared,()⟩)
          (fun a => if a = side r.choice i then pub T r i else sibling r.choice K i)
          (messages T s r.choice i) s.offsets (Function.uncurry s.coins (head r.choice i)))
        (side r.choice i) (s.offsets (side r.choice i)) := by
    dsimp only [plain,body,heads]
    rw [hu,hm,ho,hv',← he]
    rfl
  simp only [restored,hv',hd,Function.comp_apply,messages,selected,pub,ne_eq,← not_forall,ite_not]
end Decoding
end QromOT.BatchOT.Grouped.Shape.Encoding
