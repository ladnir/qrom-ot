module

public import QromOT.Grouped.EightReads

/-! # The selected-branch reads and the receiver's rejection path -/

@[expose] public noncomputable section
namespace QromOT.BatchOT.Grouped.Eight
open Cslib Protocol QromOT.BatchOT.Grouped.Eight.Ring
set_option synthInstance.maxSize 3000
set_option maxHeartbeats 900000

namespace Suite
variable {S : Suite}

open scoped Classical

def start (r : S.TapeR) : S.Code S.KeysMsg :=
  gather fun i => do
    let a := r.choice i
    let A ← fetch S .matrix i
    let f ← fetch S .outer (i,a,r.z i)
    let t := S.pub A (r.secret i) - f
    let h ← fetch S .inner (i,a,t,r.l i)
    return (t,(layout.view a).symm (r.l i,r.z i + h))

def startCost (S : Suite) := Fintype.card S.G * 3

theorem start_runs (T : S.Book) (r : S.TapeR) :
    Runs T (start r) (first (table T) S.pub r) S.startCost := by
  unfold start startCost
  refine gathered T _ _ (fun i => ?_)
  refine (fetched T .matrix i).bind (n := 2) ?_
  refine (fetched T .outer _).bind (n := 1) ?_
  refine (fetched T .inner _).bind (n := 0) ?_
  exact done T _

def selectedPad (r : S.TapeR) (L : Body S.G) (offset : R × R) (i : S.G) : S.Code Vector := do
  let a := r.choice i
  let z ← fetch S .shift (L.ξ,a)
  let x := S.decode offset (r.secret i) (L.heads i) (L.hints i a) z
  fetch S .pad (L.ξ,i,a,x)

def selectedAt (T : S.Book) (r : S.TapeR) (L : Body S.G) (i : S.G) :=
  (table T).pads L.ξ i (r.choice i) (readSeed (table T) S.decode r L i)

theorem selected_runs (T : S.Book) (r : S.TapeR) (L : Body S.G) (i : S.G) :
    Runs T (selectedPad r L (table T).offset i) (selectedAt T r L i) 2 := by
  unfold selectedPad
  refine (fetched T .shift _).bind (n := 1) ?_
  exact fetched T .pad _

def check (r : S.TapeR) (k : S.KeysMsg) (R : S.ReplyMsg) : S.Code (Option (Rows S.G)) := do
  let d ← fetch S .first k
  let h ← fetch S .bind R.1
  let ρ ← fetch S .challenge (d,h)
  let γ ← fetch S .tweak ρ
  let c ← fetch S .check ρ
  let offset ← fetch S .offset ()
  let v ← gather (selectedPad r R.1 offset)
  let x : Rows S.G := fun p => mask R.1 p.1 (r.choice p.1) p.2 + v p.1 p.2 +
    raw r p • γ.val
  let z := fun j => mix (S.columns c j) x
  let tags ← gather fun j => fetch S .tag (R.1.η,ρ,j,S.π (z j),z j)
  return if ∀ j, R.2 j (S.π (z j)) = tags j then some x else none

def checkCost (S : Suite) := 1 + (1 + (1 + (1 + (1 + (1 +
  (Fintype.card S.G * 2 + Fintype.card S.J * 1))))))

theorem check_runs (T : S.Book) (r : S.TapeR) (k : S.KeysMsg) (R : S.ReplyMsg) :
    Runs T (check r k R) (verify (table T) S.decode r S.π k R) S.checkCost := by
  unfold check checkCost
  refine (fetched T .first _).bind ?_
  refine (fetched T .bind _).bind ?_
  refine (fetched T .challenge _).bind ?_
  refine (fetched T .tweak _).bind ?_
  refine (fetched T .check _).bind ?_
  refine (fetched T .offset ()).bind ?_
  refine (gathered T _ _ (selected_runs T r R.1)).bind ?_
  let ρ := rho (table T) k R.1
  let x := labels (table T) S.decode r R.1 ρ
  let z := fun j => mix ((table T).checks ρ j) x
  let f := fun j => (table T).tag R.1.η ρ j (S.π (z j)) (z j)
  refine (gathered T _ f (fun j => fetched T .tag _)).bind (n := 0) ?_
  dsimp only [verify]
  split_ifs <;> first | exact done T _ | contradiction

def finish (r : S.TapeR) (σ : Bits S.n) (x : Rows S.G) (Y : Payload S.n) :
    S.Code (Fin S.n → Msg) := do
  let u := correct r S.π S.B σ x
  let v ← gather fun j => fetch S .output (Y.1,j,σ j + u.2 j,mix (S.B r.matrix j) x)
  return fun j => Y.2 j (σ j) + v j

def finishCost (S : Suite) := Fintype.card (Fin S.n) * 1

theorem finish_runs (T : S.Book) (r : S.TapeR) (σ : Bits S.n) (x : Rows S.G)
    (Y : Payload S.n) :
    Runs T (finish r σ x Y) (receive (table T) r S.π S.B σ x Y) S.finishCost := by
  unfold finish finishCost
  let u := correct r S.π S.B σ x
  let f := fun j => (table T).output Y.1 j (σ j + u.2 j) (mix (S.B r.matrix j) x)
  refine (gathered T _ f (fun j => fetched T .output _)).bind (n := 0) ?_
  exact done T _

end Suite
end QromOT.BatchOT.Grouped.Eight
