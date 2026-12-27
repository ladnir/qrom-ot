import QromOT.Grouped.EightKeyLive
import QromOT.Grouped.Recovery

/-! # Extracting the two payloads from a passing eight-way response -/
noncomputable section
namespace QromOT.BatchOT.Grouped.Eight.Suite.SenderGame
open Cslib Protocol QromOT.BatchOT.Grouped.Eight.Ring
open scoped Classical
set_option synthInstance.maxSize 3000
set_option maxHeartbeats 1200000

variable {S : Suite}

abbrev Secrets (S : Suite) := S.G → Digit → S.SK
abbrev Branches (S : Suite) := S.G → Digit
abbrev Labels (S : Suite) := S.G → Digit → Vector

def enumeration (S : Suite) := Fintype.equivFin (S.G × Digit × Index)

variable (T : S.Book) (k : S.KeysMsg) (P : S.ReplyMsg) (K : Secrets S)

def branch (r : S.TapeR) (b : Branches S) : S.TapeR :=
  {r with choice := b,secret := fun i => K i (b i)}

def effective (i : S.G) (a : Digit) : Vector := fun j =>
  let D := (table T).shifts P.1.ξ a
  let t := S.decode (table T).offset (K i a) (P.1.heads i) (P.1.hints i a) D
  mask P.1 i a j + (table T).pads P.1.ξ i a t j + a j • (table T).tweak (rho (table T) k P.1)

def cols := (table T).checks (rho (table T) k P.1)
def tags := (table T).tag P.1.η (rho (table T) k P.1)
def accepted := passing S.π (cols T k P) (tags T k P) P.2 (effective T k P K)

theorem selected_eq (r : S.TapeR) (b : Branches S) :
    selected (effective T k P K) b =
      labels (table T) S.decode (branch K r b) P.1 (rho (table T) k P.1) := rfl

theorem verify_eq (r : S.TapeR) (b : Branches S) :
    verify (table T) S.decode (branch K r b) S.π k P =
      if b ∈ accepted T k P K then some (selected (effective T k P K) b) else none := by
  have h : b ∈ accepted T k P K ↔ Accept S.π (cols T k P) (tags T k P) P.2
      (selected (effective T k P K) b) := by
    unfold accepted passing
    rw [Finset.mem_filter]
    let : DecidableEq S.G := fun a b => Classical.propDecidable (a = b)
    exact and_iff_right (Finset.mem_univ _)
  rw [if_congr h rfl rfl,selected_eq T k P K r]
  simp only [verify,Accept,cols,tags]
  congr 1

def unpad (x : Rows S.G) (δ : Seed) (u : Correction S.n) (Y : Payload S.n) : S.InputPairs :=
  fun j h => Y.2 j h + (table T).output Y.1 j (h + u.2 j)
    (lam S.π δ (h + u.2 j) (mix (S.B u.1 j) x))

def offer (anchor : Branches S) (u : Correction S.n) (Y : Payload S.n) : S.InputPairs :=
  let c := effective T k P K
  unpad T (selected c anchor) (extract c anchor (enumeration S)) u Y

theorem offer_correct_or_small
    (hc : ∀ i, Function.Injective (effective T k P K i))
    (hs : Separates S.π (cols T k P) (tags T k P) (selected (effective T k P K)))
    (anchor : Branches S) (ha : anchor ∈ accepted T k P K) :
    (accepted T k P K).card ^ 2 ≤ 20 ^ Fintype.card S.G ∨
    ∀ (r : S.TapeR) (b : Branches S) (x : Rows S.G),
      verify (table T) S.decode (branch K r b) S.π k P = some x →
      ∀ (σ : Bits S.n) (Y : Payload S.n) (j : Fin S.n),
        offer T k P K anchor (correct (branch K r b) S.π S.B σ x) Y j (σ j) =
          receive (table T) (branch K r b) S.π S.B σ x Y j := by
  rcases extract_or_small (enumeration S) hc hs (T := P.2) (anchor := anchor)
    (Finset.mem_filter.mp ha).2 with sm | ⟨hd,he⟩
  · left
    rw [show Fintype.card Digit = 8 by decide] at sm
    exact sm
  right
  intro r b x hx σ Y j
  rw [verify_eq] at hx
  split at hx
  · rename_i hb
    have hl := he b (Finset.mem_filter.mp hb).2
    rw [Option.some.inj hx] at hl
    have hy := payload_label hd hl (S.B r.matrix j) (σ j)
      ((correct (branch K r b) S.π S.B σ x).2 j) rfl
    unfold offer unpad receive
    rw [show (correct (branch K r b) S.π S.B σ x).1 = r.matrix from rfl, hy]
    rfl
  · contradiction

end QromOT.BatchOT.Grouped.Eight.Suite.SenderGame
