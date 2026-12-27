module

public import QromOT.Grouped.EightSchedule

/-! # One read budget for every schedule

A trace can interleave arbitrary party inputs and network commands. The
current book may change at every step. A rejected check retires the unused
delivery budget. No bound on the number of commands is required. -/

@[expose] public noncomputable section
namespace QromOT.BatchOT.Grouped.Eight
open Cslib Protocol QromOT.BatchOT.Grouped.Eight.Ring
set_option synthInstance.maxSize 3000
set_option maxHeartbeats 900000

namespace Suite
variable {S : Suite}

def senderLeft : S.SenderPhase → ℕ
  | .start => S.replyCost + S.payloadCost
  | .ready _ => S.payloadCost
  | .done => 0

def receiverLeft : S.ReceiverPhase → ℕ
  | .start => S.startCost + (S.checkCost + S.finishCost)
  | .checking _ => S.checkCost + S.finishCost
  | .waiting _ => S.finishCost
  | .done _ => 0

def left (st : S.Memory) := senderLeft st.sp + receiverLeft st.rp

def Within (st : S.Memory) (p : S.Plan) := ∀ T, p.cost + left (p.step T).2 ≤ left st

theorem party_left (C : Finset (Fin 2)) (i : Fin 2) (x : S.Request) (st : S.Memory) :
    left (party C i x st).2 = left st := by
  unfold party
  split_ifs <;> (repeat' split) <;> rfl

theorem idle_left (st : S.Memory) (m : Option S.Message) : Within st (idle st m) := by
  intro T
  exact (zero_add (left st)).le

theorem sender_left (st : S.Memory) : Within st (senderStep st) := by
  unfold senderStep
  split
  · intro T
    rename_i _ _ _ h _
    simp only [plan,left,h,senderLeft,Nat.add_assoc,le_refl]
  · split
    · intro T
      rename_i _ _ _ _ h _ _ _ _
      simp only [plan,left,h,senderLeft,zero_add,le_refl]
    · exact idle_left _ _
  · exact idle_left _ _

theorem receiver_left (st : S.Memory) (b : Bool) : Within st (receiverStep b st) := by
  unfold receiverStep
  split
  · rename_i h
    split
    · intro T
      simp only [plan,left,h,receiverLeft]
      omega
    · exact idle_left _ _
  · rename_i _ _ _ _ h _
    split
    · exact idle_left _ _
    · intro T
      simp only [plan]
      split <;> simp only [left,h,receiverLeft] <;> omega
  · rename_i _ _ _ _ h _
    split
    · exact idle_left _ _
    · intro T
      simp only [plan,left,h,receiverLeft]
      omega
  · exact idle_left _ _

theorem network_left (C : Finset (Fin 2)) (q : S.Schedule) (st : S.Memory) :
    Within st (network C q st) := by
  unfold network
  split <;> (repeat' split) <;>
    first | apply idle_left | apply sender_left | apply receiver_left

inductive Trace (C : Finset (Fin 2)) : S.Memory → S.Memory → ℕ → Prop
  | nil (st) : Trace C st st 0
  | input {s u q} (h : Trace C s u q) (i : Fin 2) (x : S.Request) :
      Trace C s (party C i x u).2 q
  | act {s u q} (h : Trace C s u q) (cmd : S.Schedule) (T : S.Book) :
      Trace C s ((network C cmd u).step T).2 (q + (network C cmd u).cost)

theorem Trace.account {C : Finset (Fin 2)} {st u : S.Memory} {q : ℕ} (h : Trace C st u q) :
    q + left u ≤ left st := by
  induction h with
  | nil => simp
  | input _ i x ih => rw [party_left]; exact ih
  | @act u q _ cmd T ih =>
    rw [Nat.add_assoc]
    exact (Nat.add_le_add_left (network_left C cmd u T) q).trans ih

def totalReads (S : Suite) := 38 * Fintype.card S.G + 3 * Fintype.card S.J + 3 * S.n + 12

theorem initial_left (r : S.TapeR) (s : S.TapeS) : left (S := S) {r,s} = S.totalReads := by
  simp only [left,senderLeft,receiverLeft,replyCost,prepCost,payloadCost,startCost,checkCost,
    finishCost,totalReads,Digit,Bit,Fintype.card_fun,Fintype.card_fin,ZMod.card]
  ring

theorem Trace.bound {C : Finset (Fin 2)} {r : S.TapeR} {s : S.TapeS} {u : S.Memory} {q : ℕ}
    (h : Trace C {r,s} u q) : q ≤ S.totalReads := by
  have e := h.account
  rw [initial_left] at e
  omega

end Suite
end QromOT.BatchOT.Grouped.Eight
