import QromOT.Grouped.EightOffers

/-! # Public oracle reads by the corrupt-sender simulator -/
noncomputable section
namespace QromOT.BatchOT.Grouped.Eight.Suite.SenderGame
open Cslib Protocol QromOT.BatchOT.Grouped.Eight.Ring
open scoped Classical
set_option synthInstance.maxSize 3000
set_option maxHeartbeats 1200000

variable {S : Suite}

variable (T : S.Book) (k : S.KeysMsg) (P : S.ReplyMsg) (K : Secrets S) (r : S.TapeR)

def publish : S.Code S.CellKeys :=
  gather fun i => do
    let A ← fetch S .matrix i.1
    return S.pub A (K i.1 i.2)

def publicAt : S.CellKeys := fun i => S.pub ((table T).matrix i.1) (K i.1 i.2)

theorem publish_runs :
    Runs T (publish K) (publicAt T K) (Fintype.card S.CellIndex * 1) :=
  gathered _ _ _ fun i => (fetched T .matrix i.1).bind (n := 0) (done T _)

def allLabels : S.Code (Labels S) := do
  let d ← fetch S .first k
  let h ← fetch S .bind P.1
  let ρ ← fetch S .challenge (d,h)
  let γ ← fetch S .tweak ρ
  let o ← fetch S .offset ()
  let v ← gather fun i => gather fun a =>
    selectedPad (branch K r (fun _ => a)) P.1 o i
  return fun i a j => mask P.1 i a j + v i a j + a j • γ.val

def labelCost (S : Suite) :=
  1 + (1 + (1 + (1 + (1 + Fintype.card S.G * (Fintype.card Digit * 2)))))

theorem labels_runs : Runs T (allLabels k P K r) (effective T k P K) (labelCost S) := by
  unfold allLabels labelCost
  refine (fetched T .first k).bind ?_
  refine (fetched T .bind P.1).bind ?_
  refine (fetched T .challenge _).bind ?_
  refine (fetched T .tweak _).bind ?_
  refine (fetched T .offset ()).bind ?_
  let v := fun i a => selectedAt T (branch K r (fun _ => a)) P.1 i
  refine (gathered T _ v (fun i => gathered T _ (v i)
    (fun a => selected_runs T (branch K r (fun _ => a)) P.1 i))).bind (n := 0) ?_
  exact done T _

def readOffers (x : Rows S.G) (δ : Seed) (u : Correction S.n) (Y : Payload S.n) :
    S.Code S.InputPairs := do
  let v ← gather fun j => gather fun h =>
    fetch S .output (Y.1,j,h + u.2 j,lam S.π δ (h + u.2 j) (mix (S.B u.1 j) x))
  return fun j h => Y.2 j h + v j h

theorem offers_runs (x : Rows S.G) (δ : Seed) (u : Correction S.n) (Y : Payload S.n) :
    Runs T (readOffers x δ u Y) (unpad T x δ u Y)
      (Fintype.card (Fin S.n) * (Fintype.card Bit * 1)) := by
  let v := fun j h => (table T).output Y.1 j (h + u.2 j)
    (lam S.π δ (h + u.2 j) (mix (S.B u.1 j) x))
  unfold readOffers
  refine (gathered T _ v (fun j => gathered T _ (v j) fun _ =>
    fetched T .output _)).bind (n := 0) ?_
  exact done T _

end QromOT.BatchOT.Grouped.Eight.Suite.SenderGame
