module

public import QromOT.Grouped.Oracle
public import QromOT.Grouped.Table

/-! # Four-round batch OT, with one or two raw bits per public shift -/

@[expose] public section
namespace QromOT.BatchOT.Grouped.Shape

variable {P : Params} (S : Shape P)

structure Receiver where
  choice : S.G → S.A
  key : S.G → P.KeyCoins
  z : S.G → P.Pad
  l : S.G → P.Pad
  matrix : P.OutSeed

structure Sender where
  base : P.Row → P.L
  difference : {δ : P.L // P.π δ = 1}
  salt : P.Salt
  offsets : ZMod 2 → P.Offset
  coins : S.G → S.H → P.EncCoins
  randomness : S.G → S.A → S.codec.Random
  finalSalt : P.OutSalt

variable {S} (T : S.Table)

def pub (r : S.Receiver) (i : S.G) := P.pubKey (T ⟨.matrix,i⟩) (r.key i)

/-- Round 1. A single hidden key and two address pads per group. -/
def first (r : S.Receiver) : S.First := fun i =>
  S.layout.hideKey (fun a z => T ⟨.outer,i,a,z⟩)
    (fun a t l => T ⟨.inner,i,a,t,l⟩) (r.choice i) (pub T r i) (r.z i) (r.l i)

def keys (k : S.First) (i : S.G) := (S.cells i).keys S.layout T (k i)

def encode (s : S.Sender) (δ : P.L) (i : S.G) (a : S.A) :=
  S.codec.pack (pad T i a) (s.randomness i a)
    (fun j => s.base (S.coord (i,j)) + S.bits a j • δ)

def heads (s : S.Sender) (k : S.First) (δ : P.L) (i : S.G) (h : S.H) : P.RowCt :=
  P.encrypt (T ⟨.matrix,i⟩) (T ⟨.shared,()⟩)
    (fun b => keys T k i (S.tail.symm (h,b)))
    (fun b => (encode T s δ i (S.tail.symm (h,b))).1)
    s.offsets (s.coins i h)

/-- The actual difference used to build the body is an explicit argument.
The simulator substitutes the tweak here before programming the digest. -/
def body (s : S.Sender) (k : S.First) (δ : P.L) : S.Body :=
  (s.salt, s.offsets 0, s.offsets 1, heads T s k δ, fun i a => (encode T s δ i a).2)

def tags (s : S.Sender) (ρ : P.Seed) (δ : P.L) (j : P.Check) (v : ZMod 2) : ZMod 2 :=
  tag T s.salt ρ j v (lam P.π δ v (mix (checks T ρ j) s.base))

/-- Round 2. The second component is private sender state. -/
def respond (s : S.Sender) (k : S.First) : S.Response × P.L :=
  let L := body T s k s.difference.val
  let ρ := hash T k L
  let δ := s.difference.val + gamma T ρ
  ((L, tags T s ρ δ), δ)

def plain (L : S.Body) (i : S.G) (a : S.A) (sk : P.Secret) : P.L :=
  let hb := S.tail a
  P.dec (T ⟨.shared,()⟩) sk (L.2.2.2.1 i hb.1) hb.2 (P.offset L.2.1 L.2.2.1 hb.2)

def decoded (L : S.Body) (i : S.G) (a : S.A) (sk : P.Secret) : S.I → P.L :=
  S.codec.unpack (pad T i a) (plain T L i a sk) (L.2.2.2.2 i a)

def labels (r : S.Receiver) (ρ : P.Seed) (L : S.Body) (p : P.Row) : P.L :=
  let ij := S.coord.symm p
  let a := r.choice ij.1
  decoded T L ij.1 a (P.secret (r.key ij.1)) ij.2 + S.bits a ij.2 • gamma T ρ

def valid (L : S.Body) : Prop := ∀ i h, P.formatValid (L.2.2.2.1 i h) = true

/-- Check every head, then the slot of every combined label. -/
def verify (r : S.Receiver) (digest : BitVec P.wb) (R : S.Response) : Option (P.Row → P.L) :=
  let ρ := T ⟨.challenge, digest, T ⟨.bind,R.1⟩⟩
  let x := labels T r ρ R.1
  if (∀ i h, P.formatValid (R.1.2.2.2.1 i h) = true) ∧
      (∀ j, R.2 j (P.π (mix (checks T ρ j) x)) =
        tag T R.1.1 ρ j (P.π (mix (checks T ρ j) x)) (mix (checks T ρ j) x)) then some x
  else none

/-- Round 3 is sent only on successful verification. -/
def correct (r : S.Receiver) (σ : P.Choice) (x : P.Row → P.L) : Correction P :=
  (r.matrix, fun j => σ j + P.π (mix (P.outRow r.matrix j) x))

/-- Round 4. The sender masks both payloads. -/
def send (s : S.Sender) (M : P.Pairs) (δ : P.L) (u : Correction P) : Payload P :=
  (s.finalSalt, fun j h => M j h + output T s.finalSalt j (h + u.2 j)
    (lam P.π δ (h + u.2 j) (mix (P.outRow u.1 j) s.base)))

def receive (r : S.Receiver) (σ : P.Choice) (x : P.Row → P.L) (Y : Payload P) : P.Output :=
  fun j => Y.2 j (σ j) + output T Y.1 j (σ j + (correct r σ x).2 j)
    (mix (P.outRow r.matrix j) x)

/-- The completed path, with an explicit failed verification. -/
def run (r : S.Receiver) (s : S.Sender) (σ : P.Choice) (M : P.Pairs) : Option P.Output :=
  let k := first T r
  let R := respond T s k
  (verify T r (T ⟨.first,k⟩) R.1).map fun x =>
    receive T r σ x (send T s M R.2 (correct r σ x))

end QromOT.BatchOT.Grouped.Shape
