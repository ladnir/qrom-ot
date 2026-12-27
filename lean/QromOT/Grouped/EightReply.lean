module

public import QromOT.Grouped.EightReads

/-! # Adaptive reads of the eight-way sender

The response saves the zero-branch labels and the effective difference.
No packet or encryption is replayed to answer a later correction. -/

@[expose] public noncomputable section
namespace QromOT.BatchOT.Grouped.Eight
open Cslib Protocol QromOT.BatchOT.Grouped.Eight.Ring
set_option synthInstance.maxSize 3000
set_option maxHeartbeats 900000

namespace Suite
variable {S : Suite}

abbrev Saved (S : Suite) := Rows S.G × Seed

def recoverKey (s : S.TapeS) (k : S.KeysMsg) (i : S.G) (a : Digit) : S.Code Key := do
  let p := layout.view a (k i).2
  let h ← fetch S .inner (i,a,(k i).1,p.1)
  let f ← fetch S .outer (i,a,p.2 + h)
  let z ← fetch S .shift (s.ξ,a)
  return ((k i).1 + f,z)

theorem recoverKey_runs (T : S.Book) (s : S.TapeS) (k : S.KeysMsg) (i : S.G) (a : Digit) :
    Runs T (recoverKey s k i a) (keys (table T) s k i a) 3 := by
  unfold recoverKey
  refine (fetched T .inner _).bind (n := 2) ?_
  refine (fetched T .outer _).bind (n := 1) ?_
  refine (fetched T .shift _).bind (n := 0) ?_
  exact done T _

def prepare (s : S.TapeS) (k : S.KeysMsg) : S.Code (Body S.G × Rows S.G) := do
  let d ← fetch S .offset ()
  let A ← gather (fun i => fetch S .matrix i)
  let K ← gather (fun i => gather (recoverKey s k i))
  let y := fun i => draw (A i) d (K i) (s.coins i)
  let t := fun i a => splitTail S.parity ((y i).2 a)
  let v ← gather (fun i => gather (fun a => fetch S .pad (s.ξ,i,a,(t i a).2)))
  let L : Body S.G := ⟨s.ξ,s.η,fun i => (y i).1,fun i a => (t i a).1,
    fun i a => MaskTranslation.masks id 0 v s.difference i a.val⟩
  return (L,fun p => v p.1 0 p.2)

def prepCost (S : Suite) := 1 + (Fintype.card S.G * 1 +
  (Fintype.card S.G * (Fintype.card Digit * 3) + Fintype.card S.G * (Fintype.card Digit * 1)))

theorem prepare_runs (T : S.Book) (s : S.TapeS) (k : S.KeysMsg) :
    Runs T (prepare s k)
      (body (table T) S.parity s k s.difference,base (table T) S.parity s k) S.prepCost := by
  unfold prepare prepCost
  refine (fetched T .offset ()).bind ?_
  refine (gathered T _ (table T).matrix (fun i => fetched T .matrix i)).bind ?_
  refine (gathered T _ (keys (table T) s k) (fun i =>
    gathered T _ _ (recoverKey_runs T s k i))).bind ?_
  refine (gathered T _ (streams (table T) S.parity s k) (fun i =>
    gathered T _ _ (fun a => fetched T .pad _))).bind (n := 0) ?_
  exact done T _

def reply (s : S.TapeS) (k : S.KeysMsg) : S.Code (S.ReplyMsg × S.Saved) := do
  let (L,b) ← prepare s k
  let d ← fetch S .first k
  let h ← fetch S .bind L
  let ρ ← fetch S .challenge (d,h)
  let γ ← fetch S .tweak ρ
  let c ← fetch S .check ρ
  let δ := s.difference + γ.val
  let tags ← gather fun j => gather fun v =>
    fetch S .tag (s.η,ρ,j,v,lam S.π δ v (mix (S.columns c j) b))
  return ((L,tags),(b,δ))

def replyCost (S : Suite) := S.prepCost + (1 + (1 + (1 + (1 + (1 +
  Fintype.card S.J * (Fintype.card Bit * 1))))))

def replyAt (T : S.Book) (s : S.TapeS) (k : S.KeysMsg) : S.ReplyMsg × S.Saved :=
  let R := respond (table T) S.parity s S.π k
  (R.1, base (table T) S.parity s k, R.2)

theorem reply_runs (T : S.Book) (s : S.TapeS) (k : S.KeysMsg) :
    Runs T (reply s k) (replyAt T s k) S.replyCost := by
  unfold reply replyCost
  refine (prepare_runs T s k).bind ?_
  refine (fetched T .first k).bind ?_
  refine (fetched T .bind _).bind ?_
  refine (fetched T .challenge _).bind ?_
  refine (fetched T .tweak _).bind ?_
  refine (fetched T .check _).bind ?_
  refine (gathered T _ (replyAt T s k).1.2 (fun j =>
    gathered T _ _ (fun v => fetched T .tag _))).bind (n := 0) ?_
  exact done T _

def payload (s : S.TapeS) (b : S.Saved) (M : S.InputPairs) (u : Correction S.n) :
    S.Code (Payload S.n) := do
  let masks ← gather fun j => gather fun h =>
    fetch S .output (s.ζ,j,h + u.2 j,lam S.π b.2 (h + u.2 j) (mix (S.B u.1 j) b.1))
  return (s.ζ,fun j h => M j h + masks j h)

def payloadAt (T : S.Book) (s : S.TapeS) (b : S.Saved) (M : S.InputPairs)
    (u : Correction S.n) : Payload S.n :=
  (s.ζ,fun j h => M j h + (table T).output s.ζ j (h + u.2 j)
    (lam S.π b.2 (h + u.2 j) (mix (S.B u.1 j) b.1)))

def payloadCost (S : Suite) := Fintype.card (Fin S.n) * (Fintype.card Bit * 1)

theorem payload_runs (T : S.Book) (s : S.TapeS) (b : S.Saved) (M : S.InputPairs)
    (u : Correction S.n) : Runs T (payload s b M u) (payloadAt T s b M u) S.payloadCost := by
  unfold payload payloadCost
  let f := fun (j : Fin S.n) (h : Bit) => (table T).output s.ζ j (h + u.2 j)
    (lam S.π b.2 (h + u.2 j) (mix (S.B u.1 j) b.1))
  refine (gathered T _ f (fun j => gathered T _ (f j) (fun h => fetched T .output _))).bind
    (n := 0) ?_
  exact done T _

end Suite
end QromOT.BatchOT.Grouped.Eight
