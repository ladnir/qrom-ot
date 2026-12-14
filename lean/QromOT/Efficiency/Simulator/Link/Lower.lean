import QromOT.Efficiency.Simulator.Link.Elementary
import CslibFrontier.Languages.Probabilistic.Oracle.Substitution.RunWith

/-! # Local substitution of simulator device instructions -/

noncomputable section
namespace QromOT.BatchOT.Global.CertifiedSimLower

open Cslib Cslib.Quantum Cslib.Crypto.Protocols.UC Cslib.Crypto.Protocols.UC.Quantum
open QromOT.BatchOTq
open OracleComp (QueriesSatisfy)

variable {W ι : Type} {L I : ι → Type}

abbrev Load (W : Type) (L I : ι → Type) :=
  {n : ℕ} → (Fin n ↪ W) → (Fin n → Bool) → ProbOracleComp (QPorts W L I) Unit

/-- Only constant XOR gates need to be replaced. Ordinary imports and measurements
pass through, as do gates already in the elementary instruction set. -/
def IsLowerable : ℕ ⊕ (QOp W ⊕ (Σ i, L i ↪ W)) → Prop
  | .inr (.inl ⟨n, _, .unitary g⟩) =>
    Elementary g ∨ ∃ v : Fin n → Bool, g = OracleLayout.xorConstGate v
  | _ => True

open Classical in
/-- Syntax-level proof translator. The emitted elementary program is specified
elsewhere directly from the clear word, so no gate recognition is needed at runtime. -/
def replace (load : Load W L I) :
    (q : QOp W ⊕ (Σ i, L i ↪ W)) → ProbOracleComp (QPorts W L I) (QPorts W L I q)
  | .inl ⟨n, e, .unitary g⟩ =>
    if h : ∃ v : Fin n → Bool, g = OracleLayout.xorConstGate v then load e h.choose
    else ProbOracleComp.query (spec := QPorts W L I) (.inl ⟨n, e, .unitary g⟩)
  | .inl ⟨n, e, .measure⟩ => ProbOracleComp.query (spec := QPorts W L I) (.inl ⟨n, e, .measure⟩)
  | .inr x => ProbOracleComp.query (spec := QPorts W L I) (.inr x)

theorem replace_elementary (load : Load W L I)
    (hel : ∀ n (e : Fin n ↪ W) v, QueriesSatisfy IsElementaryReq (load e v))
    (q : QOp W ⊕ (Σ i, L i ↪ W)) (hq : IsLowerable (.inr q)) :
    QueriesSatisfy IsElementaryReq (replace load q) := by
  rcases q with ⟨n,e,a⟩ | q
  · cases a with
    | measure => exact .query (p := IsElementaryReq) trivial
    | unitary g =>
      simp only [replace]
      split
      · exact hel _ _ _
      · exact .query (p := IsElementaryReq) (hq.resolve_right ‹_›)
  · exact .query (p := IsElementaryReq) trivial

theorem satisfies_simulate {J K α : Type} {S : J → Type} {T : K → Type}
    {p : ℕ ⊕ J → Prop} {p' : ℕ ⊕ K → Prop} (hs : ∀ n, p' (.inl n))
    (f : (q : J) → ProbOracleComp T (S q))
    (hf : ∀ q, p (.inr q) → QueriesSatisfy p' (f q))
    {Y : ProbOracleComp S α} (hY : QueriesSatisfy p Y) :
    QueriesSatisfy p' (ProbOracleComp.simulate f Y) := by
  induction Y using ProbOracleComp.induction with
  | pure => exact .pure _
  | sample_bind n k ih =>
    rw [ProbOracleComp.sample_unifFin] at hY
    rw [ProbOracleComp.simulate_bind, ProbOracleComp.simulate_sample, ProbOracleComp.sample_unifFin]
    exact (QueriesSatisfy.query (hs n)).bind fun r =>
      ih r ((QueriesSatisfy.liftBind_iff.mp hY).2 r)
  | query_bind q k ih =>
    obtain ⟨hq, hk⟩ := QueriesSatisfy.liftBind_iff.mp hY
    rw [ProbOracleComp.simulate_bind, ProbOracleComp.simulate_query]
    exact (hf q hq).bind fun r => ih r (hk r)

theorem lower_elementary (load : Load W L I)
    (hel : ∀ n (e : Fin n ↪ W) v, QueriesSatisfy IsElementaryReq (load e v))
    {α : Type} {p : ProbOracleComp (QPorts W L I) α}
    (hp : QueriesSatisfy (IsLowerable (L := L)) p) :
    QueriesSatisfy IsElementaryReq (ProbOracleComp.simulate (replace load) p) := by
  exact satisfies_simulate (fun _ => trivial) (replace load) (replace_elementary load hel) hp

/-- Changing just the representation of constant XOR instructions preserves
the complete result and state law whenever the physical handler interprets
the emitted X sequence as the original unitary. -/
theorem runWith_replace {σ α : Type} (load : Load W L I)
    (h : (q : QOp W ⊕ (Σ i, L i ↪ W)) → StateT σ PMF (QPorts W L I q))
    (physical : ∀ n (e : Fin n ↪ W) v s, ProbOracleComp.runWith h (load e v) s =
      h (.inl ⟨n,e,.unitary (OracleLayout.xorConstGate v)⟩) s)
    (p : ProbOracleComp (QPorts W L I) α) (s : σ) :
    ProbOracleComp.runWith h (ProbOracleComp.simulate (replace load) p) s =
      ProbOracleComp.runWith h p s := by
  rw [ProbOracleComp.runWith_simulate]
  congr 1
  funext q s
  rcases q with ⟨n,e,a⟩ | q
  · cases a with
    | measure => apply ProbOracleComp.runWith_query
    | unitary g =>
      simp only [replace]
      split
      next hv => rw [physical, ← hv.choose_spec]
      next => apply ProbOracleComp.runWith_query
  · apply ProbOracleComp.runWith_query

end QromOT.BatchOT.Global.CertifiedSimLower
