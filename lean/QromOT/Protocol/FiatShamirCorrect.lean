module

public import QromOT.Protocol.FiatShamirProtocol
public import QromOT.Security.Receiver.Bind.Uniform
public import QromOT.Security.Passive.Pilot

/-! # Honest use of the transcript challenge

The joint law retains the entire final oracle and hence any continuation after the
reply. The first packet and encrypted body must be fixed independently of the challenge
table at the draw. A prior quantum observation correlated with this table is outside the lemma.
-/
@[expose] public noncomputable section
namespace QromOT.BatchOT.FS
open QromOT.BatchOTq QromOT.BatchOT.Passive Cslib Cslib.Probability
variable {P : Params}

/-- Draw the honest response with an independent seed and program its single oracle
entry. This preserves the joint law of the response, sender state and final oracle. -/
theorem honestProgram [Nonempty P.Seed] {α : Type} (T : P.Table) (hb : P.BindTable)
    (first : P.Flight1 → BitVec P.wb) (s : SendCoins P) (K : P.Flight1)
    (next : (Digests P → P.Seed) → P.Flight4 × P.L → PMF α) :
    (Cslib.Probability.PMF.uniformOfFintype (Digests P → P.Seed)).bind (fun H =>
      next H (respond T ⟨first, H⟩ hb s K)) =
    (Cslib.Probability.PMF.uniformOfFintype (Digests P → P.Seed)).bind (fun H =>
      (Cslib.Probability.PMF.uniformOfFintype P.Seed).bind fun ρ =>
        let L := Sender.packet T s K
        next (Function.update H (first K, hb L) ρ) ((L, Sender.tags T s ρ), Sender.delta T s ρ)) :=
  QromOT.BatchOTq.Receiver.Bind.unif_point_resample (first K, hb (Sender.packet T s K))
    (fun H ρ => next H ((Sender.packet T s K, Sender.tags T s ρ), Sender.delta T s ρ))

/-- Successful decryption of the selected rows suffices for an honest response to pass
the four-round implementation's checks, for every transcript hash table. -/
theorem honestCheck (fmt : HonestFormat P) (T : P.Table) (H : Hashes P)
    (hb : P.BindTable) (r : RecvCoins P) (s : SendCoins P) (K : P.Flight1)
    (hdec : let ρ := seed H hb K (Sender.packet T s K)
            Receiver.labels T r ρ (Sender.packet T s K) =
              trueLabels s r.b (Sender.delta T s ρ)) :
    check T H hb r (H.first K) (respond T H hb s K).1 =
      some (trueLabels s r.b (respond T H hb s K).2) := by
  let ρ := seed H hb K (Sender.packet T s K)
  let r' : RecvCoins P := { r with ρ := ρ }
  have ha := BatchOTq.Passive.accepts_of_labels fmt T hb r' s K hdec
  rw [check_eq_interactive]
  change (if Receiver.accepts T hb r' _ _ then some (Receiver.labels T r' ρ _) else none) = _
  split
  · exact congrArg some hdec
  · rename_i h
    exact (h ha).elim

/-- Output of the four wire algorithms on an honestly relayed transcript. -/
def honestOutput (T : P.Table) (H : Hashes P) (hb : P.BindTable)
    (r : RecvCoins P) (s : SendCoins P) (σ : P.Choice) (msgs : P.Pairs) : Option P.Output := do
  let K := Receiver.flight1 T r
  let response := respond T H hb s K
  let labels ← check T H hb r (H.first K) response.1
  let u ← Receiver.flight5 r σ (some labels)
  let Y ← Sender.flight6 T s msgs (some response) (some u)
  Receiver.output T r σ (some labels) (some Y)

/-- For every hash table, successful raw row decryption implies honest delivery of
the chosen messages. The decryption premise is independent of both transcript hashes. -/
theorem honestOutput_eq (fmt : HonestFormat P) (T : P.Table) (H : Hashes P)
    (hb : P.BindTable) (r : RecvCoins P) (s : SendCoins P) (σ : P.Choice) (msgs : P.Pairs)
    (rows : let L := Sender.packet T s (Receiver.flight1 T r)
            ∀ i, P.dec T.shared (P.secret (r.key i)) (L.2.2.2 i) (r.b i)
              (P.offset L.2.1 L.2.2.1 (r.b i)) = s.r i + r.b i • s.Δ₀.1) :
    honestOutput T H hb r s σ msgs = some (fun j => msgs j (σ j)) := by
  let K := Receiver.flight1 T r
  let L := Sender.packet T s K
  let ρ := seed H hb K L
  have hdec : Receiver.labels T r ρ L = trueLabels s r.b (Sender.delta T s ρ) := by
    funext i
    simp only [Receiver.labels, trueLabels, Sender.delta, smul_add, ← add_assoc]
    exact congrArg (· + r.b i • T.gamma ρ) (rows i)
  dsimp only [honestOutput]
  rw [honestCheck fmt T H hb r s (Receiver.flight1 T r) hdec]
  apply congrArg some
  funext j
  exact honest_recover P.π add_self_eq_zero_of_zmod2 (T.out s.ζ j) (msgs j)
    (pi_delta T s ρ) (P.outRow r.ab j) s.r r.b rfl (σ := σ j) rfl

end QromOT.BatchOT.FS
