module

public import QromOT.Grouped.Protocol
public import QromOT.Grouped.Recovery

/-! # Recovering a malicious sender's ideal offers from the actual packet

The comparison hybrid has independent key coins for every branch. The
receiver holds the selected coins. The simulator uses all the coins and
one passing anchor, without enumerating all the passing choices.
-/

@[expose] public noncomputable section
namespace QromOT.BatchOT.Grouped.Shape

variable {P : Params} {S : Shape P} (T : S.Table) (d : BitVec P.wb) (R : S.Response)
  (K : S.G → S.A → P.KeyCoins)

def packetChallenge := T ⟨.challenge,d,T ⟨.bind,R.1⟩⟩

def columns (j : P.Check) := checks T (packetChallenge T d R) j ∘ S.coord

def verifier := tag T R.1.1 (packetChallenge T d R)

def effective (i : S.G) (a : S.A) (j : S.I) :=
  decoded T R.1 i a (P.secret (K i a)) j + S.bits a j • gamma T (packetChallenge T d R)

def accepted := passing P.π (columns T d R) (verifier T d R) R.2 (effective T d R K)

def branch (r : S.Receiver) (b : S.G → S.A) : S.Receiver :=
  { r with choice := b, key := fun i => K i (b i) }

theorem regroup (a : P.Row → ZMod 2) (x : P.Row → P.L) :
    mix (a ∘ S.coord) (x ∘ S.coord) = mix a x :=
  Equiv.sum_comp S.coord (fun i => a i • x i)

theorem effective_eq (r : S.Receiver) (b : S.G → S.A) :
    selected (effective T d R K) b =
      labels T (branch K r b) (packetChallenge T d R) R.1 ∘ S.coord := by
  funext p
  simp [labels, selected, effective, branch]

theorem verify_eq (r : S.Receiver) (b : S.G → S.A) :
    verify T (branch K r b) d R =
      if b ∈ accepted T d R K then
        if ∀ i h, P.formatValid (R.1.2.2.2.1 i h) = true then
          some (labels T (branch K r b) (packetChallenge T d R) R.1)
        else none
      else none := by
  classical
  have hp : b ∈ accepted T d R K ↔ Accept P.π (checks T (packetChallenge T d R))
      (verifier T d R) R.2 (labels T (branch K r b) (packetChallenge T d R) R.1) := by
    unfold accepted passing
    rw [Finset.mem_filter, effective_eq T d R K r b]
    refine Iff.trans (and_iff_right ?_) ?_
    · let : DecidableEq S.G := fun a b => Classical.propDecidable (a = b)
      exact Finset.mem_univ b
    simp only [Accept, columns, regroup]
  unfold verify
  rw [if_congr hp rfl rfl]
  simp only [Accept, verifier, packetChallenge]
  split_ifs <;> grind

def offer (anchor : S.G → S.A) (u : Correction P) (Y : Payload P) : P.Pairs :=
  let c := effective T d R K
  let δ := extract c anchor S.cands
  fun j h => Y.2 j h + output T Y.1 j (h + u.2 j)
    (lam P.π δ (h + u.2 j) (mix (P.outRow u.1 j ∘ S.coord) (selected c anchor)))

/-- The simulator needs one accepted branch vector, not the receiver's
choice. The equality covers any sender-selected final payload. -/
theorem offer_correct_or_small
    (hc : ∀ i, Function.Injective (effective T d R K i))
    (hs : Separates P.π (columns T d R) (verifier T d R) (selected (effective T d R K)))
    (anchor : S.G → S.A) (ha : anchor ∈ accepted T d R K) :
    (accepted T d R K).card ^ 2 ≤ ((Fintype.card S.A + 1)^2 / 4)^Fintype.card S.G ∨
    ∀ (r : S.Receiver) (b : S.G → S.A) (x : P.Row → P.L),
      verify T (branch K r b) d R = some x →
      ∀ (σ : P.Choice) (Y : Payload P) (j : Fin P.n),
        offer T d R K anchor (correct (branch K r b) σ x) Y j (σ j) =
          receive T (branch K r b) σ x Y j := by
  classical
  rcases extract_or_small S.cands hc hs (T := R.2) (anchor := anchor) (Finset.mem_filter.mp ha).2 with
    sm | ⟨hd,he⟩
  · exact Or.inl sm
  right
  intro r b x hx σ Y j
  rw [verify_eq] at hx
  split at hx
  case isFalse => contradiction
  next hb =>
    split at hx
    case isFalse => contradiction
    have hi := Option.some.inj hx
    have eq : selected (effective T d R K) b = x ∘ S.coord := by
      rw [effective_eq T d R K r b, hi]
    have hl := he b (Finset.mem_filter.mp hb).2
    rw [eq] at hl
    have hy := payload_label hd hl (P.outRow r.matrix j ∘ S.coord) (σ j)
      ((correct (branch K r b) σ x).2 j) (by rw [regroup]; rfl)
    rw [regroup] at hy
    unfold offer receive
    rw [show (correct (branch K r b) σ x).1 = r.matrix from rfl, hy]
    rfl

end QromOT.BatchOT.Grouped.Shape
