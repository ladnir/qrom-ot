module

public import QromOT.Security.Sender.Bridge.FullReply

/-!
# Complete bookkeeping on the support of packet activations

These rules concern every possible outcome of a call. No distributional or cost
assumption is needed for the sender's mark invariant.
-/

public section

namespace QromOT.BatchOTq.Sender.Bridge

open Cslib Cslib.Crypto.Protocols.UC Cslib.Crypto.Protocols.UC.Quantum
  Cslib.Crypto.Protocols.UC.Quantum.Extraction

variable {X : Type} [Fintype X] [LinearOrder X] {a n : ℕ}

/-- Querying the compressed database does not modify the cut, the log or the flag. -/
theorem mem_support_queryAct (addr : (Fin a → Bool) → Option X) (b : Book X n)
    {y : Unit × Book X n}
    (hy : y ∈ OracleComp.support
      (((ExtractableOracle n addr).handle (.ro (.query fun _ => false))).run b)) : y.2 = b := by
  obtain ⟨_, _, rfl⟩ := OracleComp.mem_supportWith_map_iff.mp hy
  rfl

/-- A read records the value actually delivered by the measurement and decoding step. -/
theorem mem_support_readAct (x : X) (b : Book X n) {y : (Fin n → Bool) × Book X n}
    (hy : y ∈ OracleComp.support (readAct x b)) : y.2 = b.read x y.1 := by
  simp only [readAct, RoutedOracle.readStep, OracleComp.support, OracleComp.supportWith,
    Set.mem_iUnion, Set.mem_univ, exists_prop, true_and] at hy
  obtain ⟨_, _, _, rfl⟩ := hy
  rfl

/-- At the first request the reply and the recorded address coincide, including on a miss.
Later requests have the unique reply `none` and no effect on the bookkeeping. -/
theorem extract_reply (addr : (Fin a → Bool) → Option X) (t : Fin n → Bool) (b : Book X n)
    {y : Option X × Book X n}
    (hy : y ∈ OracleComp.support (((ExtractableOracle n addr).handle (.extract t)).run b)) :
    match b.cut with
    | none => y.2 = ⟨some (t, y.1), b.log, b.bad⟩
    | some _ => y = (none, b) := by
  rcases b with ⟨_ | c, log, bad⟩
  · change y ∈ OracleComp.support (extractAct t ⟨none, log, bad⟩) at hy
    simp only [extractAct, recordFirstHitStep, OracleComp.support, OracleComp.supportWith,
      Set.mem_iUnion, Set.mem_univ, exists_prop, true_and] at hy
    obtain ⟨_, _, _, rfl⟩ := hy
    rfl
  · exact hy

/-- The bookkeeping update is the same one used in the sender's joint invariant. -/
theorem mem_support_extractableOracle_extract (addr : (Fin a → Bool) → Option X)
    (t : Fin n → Bool) (b : Book X n) {y : Option X × Book X n}
    (hy : y ∈ OracleComp.support (((ExtractableOracle n addr).handle (.extract t)).run b)) :
    y.2 = b.extract t y.1 := by
  have h := extract_reply addr t b hy
  rcases b with ⟨_ | c, log, bad⟩
  · exact h
  · exact congrArg Prod.snd (show y = (none, ⟨some c, log, bad⟩) from h)

end QromOT.BatchOTq.Sender.Bridge
