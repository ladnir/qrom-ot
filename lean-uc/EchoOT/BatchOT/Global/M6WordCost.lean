import CslibFrontier.Crypto.Protocols.UC.Quantum.QPT.Lowering
import CslibFrontier.Crypto.Protocols.UC.Quantum.QueryCoupling
import CslibFrontier.Computability.Probabilistic.Oracle.QueryBounds

/-! # Weighted typed imports of a strict word interpreter

Private samples and measurements contribute nothing to an import count. A
typed continuation may be followed at the word level by supplying the
encoding of its reply. Only a bound on replies is required. Requests can
have unbounded length, for example a list of programming entries.
-/

namespace Cslib.Crypto.Protocols.UC.Quantum

open Cslib.Quantum Cslib.Probability Turing.MultiTapeTM

variable {ι V α : Type} {L E : ι → Type}

private theorem throughMeasure {Ch : Type} (k : ℕ) (p : Fin k → ℕ)
    (f : (Fin k → Bool) → FunctionOracleComp (DeviceOperation ⊕ Ch) α)
    {n m : ℕ}
    (h : ProbOracleComp.IsQueryBounded (measureBits k p >>= f) n)
    (hsize : ProbOracleComp.QueriesSatisfy (fun q => q.2.length ≤ m) (measureBits k p >>= f)) :
    ∀ a, ProbOracleComp.IsQueryBounded (f a) n ∧
      ProbOracleComp.QueriesSatisfy (fun q => q.2.length ≤ m) (f a) := by
  induction k generalizing n with
  | zero =>
    rw [measureBits, pure_bind] at h hsize
    intro a
    rw [Subsingleton.elim a Fin.elim0]
    exact ⟨h,hsize⟩
  | succ k ih =>
    rw [measureBits, bind_assoc] at h hsize
    intro a
    have hq := (OracleComp.IsCostBounded.liftBind_iff.mp h).2 [a 0]
    have hs := (OracleComp.QueriesSatisfy.liftBind_iff.mp hsize).2 [a 0]
    simp only [bind_assoc, pure_bind] at hq hs
    have ha := ih (fun i => p i.succ) (fun w => f (Fin.cons (a 0) w)) hq hs (fun i => a i.succ)
    rw [show Fin.cons (a 0) (fun i => a i.succ) = a from funext (Fin.cases rfl (fun _ => rfl))] at ha
    exact ⟨ha.1.mono (Nat.sub_le _ _), ha.2⟩

theorem portCost_of_word_bounds (i : WordInterface E) {card : ι → ℕ}
    (lend : ∀ q, L q ≃ Fin (card q)) (pos : WirePos V) (limit : ℕ)
    (fits : ∀ q r, (i.reply q r).length ≤ limit)
    {p : ProbOracleComp (QPorts V L E) α} {n m rate : ℕ}
    (h : ProbOracleComp.IsQueryBounded (qLowerWith i lend pos limit p) n)
    (hsize : ProbOracleComp.QueriesSatisfy (fun q => q.2.length ≤ m)
      (qLowerWith i lend pos limit p))
    (cost : ι → ℕ) (hcost : ∀ j, (i.request j).length ≤ m → cost j ≤ rate) :
    OracleComp.IsCostBounded (portCost cost) p (n * rate) := by
  induction p using ProbOracleComp.induction generalizing n with
  | pure a => exact .pure ..
  | sample_bind j f ih =>
    rw [qLowerWith_bind, qLowerWith_sample] at h hsize
    exact OracleComp.IsCostBounded.liftBind_iff.mpr ⟨Nat.zero_le _, fun a =>
      ih a ((OracleComp.IsCostBounded.liftBind_iff.mp h).2 a)
        ((OracleComp.QueriesSatisfy.liftBind_iff.mp hsize).2 a)⟩
  | query_bind q f ih =>
    rw [qLowerWith_bind, qLowerWith, ProbOracleComp.simulate_query] at h hsize
    apply OracleComp.IsCostBounded.liftBind_iff.mpr
    rcases q with ⟨k,w,U | _⟩ | ⟨j,e⟩
    · refine ⟨Nat.zero_le _,fun _ => ?_⟩
      simp only [qLowerQuery, lowerOp] at h hsize
      split at h <;> rename_i hgate
      · simp only [hgate, ↓reduceIte] at hsize
        exact ih () (((OracleComp.IsCostBounded.liftBind_iff.mp h).2 []).mono (Nat.sub_le n _))
          ((OracleComp.QueriesSatisfy.liftBind_iff.mp hsize).2 [])
      · simp only [hgate, ↓reduceIte, pure_bind] at hsize
        rw [pure_bind] at h
        exact ih () h hsize
    · rw [qLowerQuery, lowerOp] at h hsize
      exact ⟨Nat.zero_le _,fun a => (throughMeasure _ _ _ h hsize a).elim (ih a)⟩
    · let req : (DeviceOperation ⊕ i.Channel) × List Bool := (.inr (i.channel j),
        encProd encBits (encList encUnary) (i.request j, lentPositions pos (lend j) e))
      let cont := fun w : List Bool => qLowerWith i lend pos limit (f (i.decodeReply j (w.take limit)))
      let step : FunctionOracleComp (DeviceOperation ⊕ i.Channel) α :=
        PFunctor.FreeM.liftBind (Sum.inr req) cont
      change ProbOracleComp.IsQueryBounded step n at h
      change ProbOracleComp.QueriesSatisfy (fun q => q.2.length ≤ m) step at hsize
      unfold step at h hsize
      obtain ⟨hn,hc⟩ := OracleComp.IsCostBounded.liftBind_iff.mp h
      obtain ⟨hs,ht⟩ := OracleComp.QueriesSatisfy.liftBind_iff.mp hsize
      change 1 ≤ n at hn
      change req.2.length ≤ m at hs
      simp only [req, length_encProd, encBits, Function.Embedding.refl_apply] at hs
      have hle := hcost j (by omega)
      have eq : n * rate = (n-1) * rate + rate := by
        conv => lhs; rw [← Nat.sub_add_cancel hn, Nat.add_mul, one_mul]
      refine ⟨show cost j ≤ n * rate by omega, fun a => ?_⟩
      have ha := hc (i.reply j a)
      have hb := ht (i.reply j a)
      unfold cont at ha hb
      rw [List.take_of_length_le (fits j a), i.decodeReply_reply] at ha hb
      exact (ih a ha hb).mono (show (n - 1) * rate ≤ n * rate - cost j by omega)

end Cslib.Crypto.Protocols.UC.Quantum
