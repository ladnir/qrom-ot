import QromOT.Grouped.Certified.Const
import QromOT.Grouped.Certified.Sender.Main
import QromOT.Grouped.Certified.HonestSlot.Main

/-! # W6: slot bookkeeping over `keyTests`

`slots_reduce` is stated at the concrete four-way instance (`encoding`, `setupPort`,
`partyPort`, `rawReal`, `routedReal`) with the control cap `hcap`, `control`, as the restated
leaves `sender_slot_reducesC` and `honest_slot_reducesC` (audit 3, `FOUR-WAY-PLAN3.md` §2.2). -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1600000
set_option synthInstance.maxSize 4096
namespace QromOT.BatchOT.Grouped.Lattice.Certified
open Cslib Cslib.Quantum Cslib.Crypto Cslib.Crypto.Protocols.UC Cslib.Crypto.Protocols.UC.Quantum
open Cslib.Crypto.Protocols.UC.Quantum.Computational
open QromOT.BatchOTq QromOT.BatchOT.Grouped.Shape QromOT.BatchOT.Grouped.Shape.Encoding
open FS.Growing FS.Growing.Regev
open scoped Classical NNReal

/-- A slot that agrees pointwise with a family `f` reduces if `f` reduces for every row context. -/
theorem reduces_of_slot {L : TestList} {i : ℕ} (f : ∀ k, Switch.Test (shape k))
    (hf : ∀ k, slotTest L i k = f k)
    (h : ∀ c : ∀ k, Context k, Reduces (fun k => wordTest k (f k) (c k))) :
    Reduces (fun k => wordTest k (slotTest L i k) (context k (slotTest L i k))) := by
  have e : (fun k => wordTest k (slotTest L i k) (context k (slotTest L i k))) =
      fun k => wordTest k (f k) (context k (slotTest L i k)) :=
    funext fun k => congrArg (fun t => wordTest k t (context k (slotTest L i k))) (hf k)
  rw [e]
  exact h _

/-- Every entry of the public-key hybrid list is one column switch of the same view. -/
theorem mem_tests_form (k : ℕ) (f : Switch.View (shape k)) (B : Finset (shape k).A)
    (l : List (shape k).A) :
    ∀ x ∈ Lattice.tests k f B l, ∃ (a : (shape k).A) (B' : Finset (shape k).A),
      x = Switch.test (key k) f B' a := by
  induction l with
  | nil => simp [Lattice.tests]
  | cons b l ih =>
    intro x hx
    rw [Lattice.tests, List.mem_cons] at hx
    rcases hx with rfl | hx
    · exact ⟨b, _, rfl⟩
    · exact ih x hx

end QromOT.BatchOT.Grouped.Lattice.Certified

namespace QromOT.BatchOT.Grouped.Lattice.FourWay
open Cslib Cslib.Quantum Cslib.Crypto Cslib.Crypto.Protocols.UC Cslib.Crypto.Protocols.UC.Quantum
open Cslib.Crypto.Protocols.UC.Quantum.Computational
open QromOT.BatchOTq QromOT.BatchOT.Grouped.Shape QromOT.BatchOT.Grouped.Shape.Encoding
open FS.Growing FS.Growing.Regev Certified
open scoped Classical

variable {Sid : Type} [Global.Session Sid] [DecidableEq Sid] (sid : Sid)

variable {AQ AR : ℕ → Type} {LA : (k : ℕ) → ℕ → AQ k → Type}
  (external : Presentation (fun k => LA k k) (fun k => netSpec (AQ k) (AR k)))

/-- T-A: slot bookkeeping, at the concrete instance with the control cap. -/
theorem slots_reduce {cap : ℕ → ℕ} (hcap : PolynomiallyBounded cap)
    (control : ∀ k q r, (external.words.reply k q r).length ≤ cap k)
    (A : Computational.Global.Adversary (deployment encoding sid setupPort)
      (boundary (LA := LA) external partyPort) realNetwork)
    (hA : (source encoding sid setupPort (LA := LA) external partyPort rawReal routedReal).Eligible A)
    (C : Finset (Fin 2))
    (Z : Computational.Global.Tester (deployment encoding sid setupPort)
      (boundary (LA := LA) external partyPort) C)
    (hZ : (source encoding sid setupPort (LA := LA) external partyPort rawReal routedReal).Tests A C Z)
    (z : ℕ → List Bool) (hz : PolynomiallyBounded fun k => (z k).length) (i : Fin 3) :
    Reduces (fun k =>
      wordTest k (slotTest (Certified.tests encoding sid setupPort external partyPort A C Z z) i k)
        (context k (slotTest (Certified.tests encoding sid setupPort external partyPort A C Z z) i k))) := by
  by_cases h0 : C = ∅
  · subst h0
    have hL (k : ℕ) : Certified.tests encoding sid setupPort external partyPort A ∅ Z z k =
        [honestTest k (encoding k) sid (Global.AuthenticatedAbsorb.joint (A k) ∅ (Z k) k (z k))
            ((Global.AuthenticatedAbsorb.joint (A k) ∅ (Z k)).init k (z k)) false,
          honestTest k (encoding k) sid (Global.AuthenticatedAbsorb.joint (A k) ∅ (Z k) k (z k))
            ((Global.AuthenticatedAbsorb.joint (A k) ∅ (Z k)).init k (z k)) true] := by
      simp only [Certified.tests, keyTests,↓reduceIte]
    fin_cases i
    · exact reduces_of_slot _ (fun k => by simp [slotTest, hL])
        (honest_slot_reducesC sid external hcap control A hA Z hZ z hz false)
    · exact reduces_of_slot _ (fun k => by simp [slotTest, hL])
        (honest_slot_reducesC sid external hcap control A hA Z hZ z hz true)
    · exact reduces_of_slot (fun _ _ => PMF.pure false) (fun k => by simp [slotTest, hL])
        reduces_const
  by_cases h1 : C = {0}
  · subst h1
    have hform (k : ℕ) : ∃ (a : (shape k).A) (B : Finset (shape k).A),
        slotTest (Certified.tests encoding sid setupPort external partyPort A {0} Z z) i k =
          Switch.test (key k) ((encoding k).senderView sid (enc k) (key k)
            (Global.AuthenticatedAbsorb.joint (A k) {0} (Z k) k (z k))
            ((Global.AuthenticatedAbsorb.joint (A k) {0} (Z k)).init k (z k))
            ((shape k).bits.symm 0)) B a := by
      have hL : Certified.tests encoding sid setupPort external partyPort A {0} Z z k =
          senderTests k (encoding k) sid (Global.AuthenticatedAbsorb.joint (A k) {0} (Z k) k (z k))
            ((Global.AuthenticatedAbsorb.joint (A k) {0} (Z k)).init k (z k)) := by
        simp only [Certified.tests, keyTests,h0, ↓reduceIte]
      have hi : (i : ℕ) < (Certified.tests encoding sid setupPort external partyPort A {0} Z z k).length := by
        rw [hL, senderTests_length]; exact i.isLt
      have hmem : (Certified.tests encoding sid setupPort external partyPort A {0} Z z k)[(i : ℕ)] ∈
          senderTests k (encoding k) sid (Global.AuthenticatedAbsorb.joint (A k) {0} (Z k) k (z k))
            ((Global.AuthenticatedAbsorb.joint (A k) {0} (Z k)).init k (z k)) := by
        rw [← hL]; exact List.getElem_mem hi
      unfold senderTests at hmem
      obtain ⟨a, B, hx⟩ := mem_tests_form k _ _ _ _ hmem
      refine ⟨a, B, ?_⟩
      rw [slotTest, List.getElem?_eq_getElem hi, Option.getD_some]
      simpa only [hL] using hx
    choose a B hab using hform
    exact reduces_of_slot _ hab
      (sender_slot_reducesC sid external hcap control A hA Z hZ z hz a B)
  · have hL (k : ℕ) : Certified.tests encoding sid setupPort external partyPort A C Z z k = [] := by
      simp only [Certified.tests, keyTests,h0, h1, ↓reduceIte]
    exact reduces_of_slot (fun _ _ => PMF.pure false) (fun k => by simp [slotTest, hL])
      reduces_const

end QromOT.BatchOT.Grouped.Lattice.FourWay
