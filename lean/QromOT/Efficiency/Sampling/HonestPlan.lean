import QromOT.Efficiency.Sampling.HonestInput

/-! # Gate count and scratch for a passive query

The inner frame is delimited, so the optional challenge entry costs two
frame widths. This is a workspace allowance, never a public read or write.
-/
noncomputable section
namespace QromOT.BatchOT.Global.CertifiedFixed
open Cslib Cslib.Quantum Cslib.Crypto.Protocols.UC Cslib.Crypto.Protocols.UC.Quantum
open QromOT.BatchOTq QromOT.BatchOT.FS Compact
open AuthenticatedLayout AuthReceiverReplay CertifiedHash Turing.MultiTapeTM
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 900000

variable {X : Type} {F : X → Params} {S : X → Type} [∀ p, Session (S p)] [∀ p, DecidableEq (S p)]
  {b : X → ℕ} {code : ∀ p, S p ↪ BitString (b p)} {C : ∀ p, Codecs (F p)} {sid : ∀ p, S p}
  {enc : X ↪ List Bool} {D : DoubleCircuit enc code C sid}

abbrev HonestPlan (P : Params) (Sid : Type) [Session Sid] :=
  PassiveReduction.Writes P → PassiveReads.Small P → Cache P Sid → CertifiedGate.Plan (A P Sid) (B P)

def honestPlan (D : DoubleCircuit enc code C sid) (p : X) (ds : List QueryData) :
    HonestPlan (F p) (S p) :=
  fun w v r => CertifiedGate.compile D (honestInput code C sid p ds w v r)

private theorem padded_length {u q k n m l z d : ℕ} (hq : q ≤ k) (hl : l ≤ 5 * n + 1)
    (hd : d ≤ z) :
    2 * (4 * u + 2 * q + 4 + l * m) + 1 + (1 + d * m) ≤ inputCap u k n m (z + 2) := by
  have := Nat.mul_le_mul_right m hl
  have := Nat.mul_le_mul_right m hd
  unfold inputCap
  simp only [Nat.add_mul,Nat.one_mul] at *
  omega

theorem honestPlan_bound (budget : GateBudget D) (p : X) (ds : List QueryData)
    (base : FixedTables.Tables (F p)) (foreign : S p → FixedTables.Tables (F p))
    (ht : ∀ x, lookup code C sid p ds (sid p,x) = readTables (fun _ : S p => base) (sid p,x))
    (hf : ∀ j, j ≠ sid p → ∀ x, lookup code C sid p ds (j,x) = readTables foreign (j,x))
    {bank writes : ℕ} (hbank : (encList queryEncoding ds).length ≤ bank)
    (w : PassiveReduction.Writes (F p)) (v : PassiveReads.Small (F p))
    (r : Cache (F p) (S p)) (hr : r.length ≤ writes) :
    let cap := inputCap (enc p).length bank (Fintype.card (F p).Row)
      (frameWidth (F p) (S p)) (writes + 2)
    let plan := honestPlan D p ds w v r
    plan.impl (honestWarmAnswer (sid p) base foreign w v r) (budget.work.eval cap) ∧
      plan.gates.length ≤ budget.gates.eval cap := by
  let i := honestInput code C sid p ds w v r
  have hcap : (doubleEncoding enc i).length ≤ inputCap (enc p).length bank
      (Fintype.card (F p).Row) (frameWidth (F p) (S p)) (writes + 2) := by
    simp only [i,honestInput,doubleEncoding,length_encProd,replayEncoding_length,
      encBits_apply,CertifiedReplay.frame_length,frameWidth,AuthReceiverReplay.A,AuthReceiverReplay.B]
    exact padded_length hbank (honestPatch_length (sid p) (nativeReply code C sid (p,ds)) w v) hr
  refine ⟨⟨(budget.bound i).1.trans (budget.work.eval_mono hcap),?_⟩,
    (budget.bound i).2.trans (budget.gates.eval_mono hcap)⟩
  rw [← honestInput_correct _ _ _ _ _ _ _ ht hf]
  exact D.correct i

end QromOT.BatchOT.Global.CertifiedFixed
