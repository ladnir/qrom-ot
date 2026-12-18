import QromOT.Grouped.OutputClock
/-! # The joint check-slot and output-slot comparison on a live transcript -/
noncomputable section
namespace QromOT.BatchOT.Grouped.Shape.Encoding
open Cslib Cslib.Quantum Cslib.Crypto.Protocols.UC Cslib.Crypto.Protocols.UC.Quantum
open Cslib.Crypto.Protocols.UC.Quantum.ProgrammableRO (State)
open QromOT.BatchOTq
set_option synthInstance.maxSize 2400
set_option maxHeartbeats 900000
variable {P : Params} {S : Shape P}

namespace Transcript
open Finset Cslib.Probability.PMF
open scoped Classical BigOperators
local notation "𝒰" => Cslib.Probability.PMF.uniformOfFintype
open QromOT.BatchOTq.Receiver.Rows
open Hidden (Odd Masks Noise)


variable (T : S.Table) (s : S.Sender) (h : BitVec P.wb) (δ : Odd P)
    (w : Hidden.Noise P) (p : Hidden.Masks P)

def bank (k : S.First) (j : P.Check) := w (s.salt,preview T k h,j)

def privateReply : Strategy S where
  first k := splitResponse T s k h (bank T s h w k)
  last := (masked T s h (fun _ => 0) p).last

theorem tags_core : CoreSame T (Hidden.embedded T s.base δ w) :=
  fun _ hd _ => Hidden.tag_miss _ _ _ _ hd

theorem after_tags :
    outputStrategy (Hidden.embedded T s.base δ w) s h δ (some p) =
      privateReply T s h w p := by
  let U := Hidden.embedded T s.base δ w
  have first : (literal U s h δ).first = (privateReply T s h w p).first := by
    funext k
    have e := tags_core T s δ w
    simp only [U,literal,same_body T s h e,same_preview T h e,Hidden.tag_reply]
    rfl
  have last : (outputStrategy U s h δ (some p)).last = (privateReply T s h w p).last := by
    funext k M u
    simp only [outputStrategy,privateReply,masked,Hidden.hiddenPayload,output,U,
      Hidden.tag_miss _ _ _ _ (by decide : Purpose.output ≠ .tag)]
  exact congrArg₂ Strategy.mk first last

def slot (x : Log S) : Hidden.View S :=
  ⟨T,s,w,(lastOf x).map fun a => (a.2,Hidden.padValue s a.2 a.1 p)⟩

def changed :=
  outputView (Hidden.embedded T s.base δ w) s h δ false (some p)

theorem changed_eq (x : Log S) :
    changed T s h δ w p x = ordinary (Hidden.edited (slot T s w p x) δ) s h x := by
  unfold changed outputView outputTable Hidden.edited slot
  cases lastOf x <;> rfl

theorem slot_core (x : Log S) :
    CoreSame T (Hidden.edited (slot T s w p x) δ) := by
  intro d ht ho a
  unfold Hidden.edited slot
  cases lastOf x with
  | none => exact Hidden.tag_miss _ _ _ _ ht a
  | some z =>
    exact (Slice.miss (Hidden.outputs s δ z.2) _ _ (fun _ e => ho (congrArg Sigma.fst e.symm))).trans
      (Hidden.tag_miss _ _ _ _ ht a)

variable {Sid W Ref : Type} [DecidableEq Sid] [Wires W] [Fintype Ref] [DecidableEq Ref]
    (sid : Sid) (E : S.Encoding Sid) (Y : E.CallerProgram W Bool) (ρ : Device W Ref)
    (g : GlobalState S Sid)


def tagScore :=
  score sid E Y ρ g (ordinary T s h) (privateReply T s h w p)

theorem slots_bound [Nonempty (Odd P)] {Q : ℕ} (hq : OracleComp.IsCostBounded (E.count W) Y Q) :
    |(𝔼 d, outputScore (Hidden.embedded T s.base d w) s h d sid E Y ρ g false (some p)) -
      tagScore T s h w p sid E Y ρ g| ≤ Q * 2 / √(Fintype.card (Odd P)) := by
  simp only [outputScore,after_tags]
  refine all_loss sid E Y ρ g hq (changed T s h · w p)
    (fun x => Hidden.marks (slot T s w p x)) (privateReply T s h w p) (ordinary T s h)
    (fun x => Hidden.disjoint _) ?_
  intro x n a ha
  rw [changed_eq]
  exact ordinary_off T s h _ (slot_core T s n w p x) x a (Hidden.off _ _ a ha)

end Transcript
end QromOT.BatchOT.Grouped.Shape.Encoding
