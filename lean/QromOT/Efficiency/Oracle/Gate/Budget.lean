import QromOT.Efficiency.Oracle.Gate.Overlay
import QromOT.Efficiency.Oracle.Hash.Budget

/-! # One polynomial workspace for every challenge and every permitted write history -/
noncomputable section
namespace QromOT.BatchOT.CertifiedHash
open Cslib Global SessionRouting AuthenticatedLayout
open Turing.MultiTapeTM ComputableInPolyTime
open Cslib.Crypto.Protocols.UC
open Global.CertifiedFixed Global.CertifiedGate

variable {A : Type} {P : A → Params} {Sid : A → Type}
  [∀ p, Session (Sid p)] [∀ p, DecidableEq (Sid p)]
  {enc : A ↪ List Bool} {s : A → ℕ} {sid : ∀ p, Sid p ↪ BitString (s p)}
  {C : ∀ p, Codecs (P p)} {target : ∀ p, Sid p}

def inputCap (pub bank rows width writes : ℕ) :=
  2 * (4 * pub + 2 * bank + 4 + 5 * rows * width) + 2 + writes * width

def frameWidth (P : Params) (Sid : Type) [Session Sid] :=
  1 + GlobalLayout.addressBits P Sid + GlobalLayout.answerBits P

theorem patched_length (enc : A ↪ List Bool) (sid : ∀ p, Sid p ↪ BitString (s p))
    (C : ∀ p, Codecs (P p)) (target : ∀ p, Sid p) (p : A)
    {k : Bool → ℕ} (seeds : DomainSeed (sid p) (C p) k)
    (ch : CorruptSender.Lattice.Challenge (P p)) (st : DirectState (P p) (Sid p)) :
    (doubleEncoding enc (patchedInput sid C target p seeds ch st)).length =
      inputCap (enc p).length (encList queryEncoding (nativeBank (sid p) (C p) seeds)).length
        (Fintype.card (P p).Row) (frameWidth (P p) (Sid p)) st.2.length := by
  simp only [patchedInput, doubleEncoding,length_encProd, replayEncoding_length,
    encBits_apply,CertifiedReplay.frame_length,targetPatch_length,inputCap,frameWidth,
    AuthReceiverReplay.A,AuthReceiverReplay.B]
  omega

structure GateBudget (D : DoubleCircuit enc sid C target) where
  work : Polynomial ℕ
  gates : Polynomial ℕ
  bound : ∀ a, D.work a ≤ work.eval (doubleEncoding enc a).length ∧
    (D.gates a).length ≤ gates.eval (doubleEncoding enc a).length

theorem gateBudget (D : DoubleCircuit enc sid C target) : Nonempty (GateBudget D) := by
  obtain ⟨u,v,h⟩ := D.bounds
  refine ⟨u,v, fun a => ⟨?_,(h a).2⟩⟩
  have := (h a).1
  omega

def senderPlan (D : DoubleCircuit enc sid C target) (p : A) {k : Bool → ℕ}
    (seeds : DomainSeed (sid p) (C p) k) (ch : CorruptSender.Lattice.Challenge (P p)) :
    SenderPlan (P p) (Sid p) :=
  fun st => CertifiedGate.compile D (patchedInput sid C target p seeds ch st)

theorem senderPlan_bound {D : DoubleCircuit enc sid C target} (budget : GateBudget D)
    (p : A) {k : Bool → ℕ} (seeds : DomainSeed (sid p) (C p) k)
    (ch : CorruptSender.Lattice.Challenge (P p)) {bank writes : ℕ}
    (hbank : (encList queryEncoding (nativeBank (sid p) (C p) seeds)).length ≤ bank)
    (st : DirectState (P p) (Sid p)) (hst : st.2.length ≤ writes) :
    let cap := inputCap (enc p).length bank (Fintype.card (P p).Row) (frameWidth (P p) (Sid p)) writes
    let plan := senderPlan D p seeds ch st
    plan.impl (directReply (sid p) (C p) (target p) seeds ch st) (budget.work.eval cap) ∧
    plan.gates.length ≤ budget.gates.eval cap := by
  let i := patchedInput sid C target p seeds ch st
  have hcap : (doubleEncoding enc i).length ≤
      inputCap (enc p).length bank (Fintype.card (P p).Row) (frameWidth (P p) (Sid p)) writes := by
    rw [patched_length]
    unfold inputCap
    exact Nat.add_le_add (by omega) (Nat.mul_le_mul_right _ hst)
  refine ⟨⟨(budget.bound i).1.trans (budget.work.eval_mono hcap), ?_⟩,
    (budget.bound i).2.trans (budget.gates.eval_mono hcap)⟩
  rw [← doubleReply_patched sid C target p seeds ch st]
  exact D.correct i

end QromOT.BatchOT.CertifiedHash
