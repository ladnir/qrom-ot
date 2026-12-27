import QromOT.Grouped.EightProgramming

/-! # The remaining transitions in the receiver proof

Changing the masks keeps the original difference in all slot calculations.
Only afterwards are unused check entries and unused outputs randomized.
EightSlotLift bounds the last two changes together. EightReceiverSuffix
reduces the mask comparison to a test after the first packet. -/

noncomputable section
namespace QromOT.BatchOT.Grouped.Eight.Suite.Encoding.Transcript
open Cslib Cslib.Quantum Cslib.Crypto.Protocols.UC Cslib.Crypto.Protocols.UC.Quantum
open Cslib.Crypto.Protocols.UC.Quantum.ProgrammableRO (State)
open QromOT.BatchOT.Global.AuthenticatedAbsorb
open QromOT.BatchOT.Grouped.Eight.Ring Protocol
open Cslib.Probability.PMF Finset
open scoped BigOperators Classical
local notation "𝒰" => Cslib.Probability.PMF.uniformOfFintype
set_option synthInstance.maxSize 3000
set_option maxHeartbeats 1800000

variable {S : Suite} {Sid W Ref : Type} (E : S.Encoding Sid) (sid : Sid)
  [Fintype Sid] [DecidableEq Sid] (enc : ProbComp Coins) (key : ProbComp S.SK)
  [Wires W] [Fintype Ref] [DecidableEq Ref] (Y : E.CallerProgram W Bool) (ρ : Device W Ref)



/-- The response body is the simulator's body. Both branches of every
tag and every output are still computed by the original sender. -/
def translated : Trial S := fun T t =>
  (visible T t,normal T t.s t.h (fun k => (response T t k).1.1))

/-- Replace just the unused check entries. -/
def checksOnly : Trial S := fun T t =>
  (visible T t,{(translated T t).2 with first := (strategy T t).first})

section
variable (T : S.Book) (t : Split.Local S) (k : S.KeysMsg)

/-- The mask change preserves all tags and the entire late payload function. -/
theorem same_branches :
    ((programmed T t).2.first k).2 = ((translated T t).2.first k).2 ∧
    (programmed T t).2.last k = (translated T t).2.last k := ⟨rfl,rfl⟩

def slot (j : S.J) :=
  S.π (mix ((table T).checks (Split.preview T k t.h) j) (response T t k).2)

theorem check_entry (j : S.J) (v : Bit) :
    ((checksOnly T t).2.first k).2 j v =
      if v = slot T t k j then ((translated T t).2.first k).2 j v else t.noise j := by
  by_cases hv : v = slot T t k j
  · subst v
    simp only [checksOnly,translated,strategy,normal,response,Split.responseAt,ordinary,
      slot,lam,add_self_eq_zero_of_zmod2,zero_smul,add_zero,↓reduceIte]
  · rw [ite_eq_right hv]
    exact ite_eq_right hv

theorem payload_entry (M : S.InputPairs) (u : Correction S.n) (j : Fin S.n) (a : Bit) :
    ((split T t).2.last k M u).2 j a =
      if a = recovered T t k u j then ((checksOnly T t).2.last k M u).2 j a else t.pads j := by
  by_cases ha : a = recovered T t k u j
  · subst a
    simp only [split,strategy,Split.payloadAt,checksOnly,translated,normal,ordinary,payloadAt,
      recovered,Split.recover,response,Split.responseAt,lam,↓reduceIte]
    have cancel (x : Bit) : u.2 j + x + u.2 j = x := by
      rw [add_comm (u.2 j) x,add_assoc,zmod2_add_self,add_zero]
    simp [cancel,zmod2_add_self]
  · rw [ite_eq_right ha]
    exact ite_eq_right ha

end

variable {AQ AR : Type} {LA : ℕ → AQ → Type}

/-- After programming, three differences of explicit experiments remain. -/
theorem receiver_hybrids (A : E.RealAdv sid AQ AR LA) (Z : E.Caller sid {1} AQ AR LA)
    (k : ℕ) (z : List Bool) {Q : ℕ}
    (hq : OracleComp.IsCostBounded (E.count _) (joint A {1} Z k z) Q) :
    let J := joint A {1} Z
    let p := fun f => (compare E sid enc (J k z) (J.init k z) f true).toReal
    |(Quantum.GlobalPort.exec E.setup (E.real sid enc key) A {1} Z k z true).toReal -
      (Quantum.GlobalPort.exec E.setup (E.ideal sid) (simulator E sid enc A) {1} Z k z true).toReal| ≤
      2 * (Q * 2 / √(Fintype.card Nonce)) +
        (|p programmed - p translated| +
          (|p translated - p checksOnly| + |p checksOnly - p split|)) := by
  refine (receiver_bound E sid enc key A Z k z hq).trans (add_le_add le_rfl ?_)
  exact (abs_sub_le _ _ _).trans (add_le_add le_rfl (abs_sub_le _ _ _))

end QromOT.BatchOT.Grouped.Eight.Suite.Encoding.Transcript
