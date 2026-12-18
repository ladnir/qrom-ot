module

public import QromOT.Grouped.Reads

/-!
# Read programs for the individual messages

The honest parties have no table in their local states. A program requests
each needed value through the typed read interface, including each seed pad.
-/

@[expose] public noncomputable section

namespace QromOT.BatchOT.Grouped

/-- The direct codec skips the pad query. The masked codec needs one
address on encoding and one on decoding. -/
class LocalCodec {L I : Type} [Zero L] (c : Codec L I) where
  input : c.Random → Option L
  output : L → Option L
  pack_at : ∀ J r x, c.pack ((input r).elim 0 (fun v _ => J v)) r x = c.pack J r x
  unpack_at : ∀ J v w, c.unpack ((output v).elim 0 (fun s _ => J s)) v w = c.unpack J v w

instance direct_local (L : Type) [Zero L] : LocalCodec (Codec.direct L) where
  input _ := none
  output _ := none
  pack_at _ _ _ := rfl
  unpack_at _ _ _ := rfl

instance masked_local (L I : Type) [AddCommGroup L] [Module (ZMod 2) L]
    [DecidableEq L] [Fintype L] [DecidableEq I] [Fintype I] : LocalCodec (Codec.masked L I) where
  input r := some r
  output s := some s
  pack_at _ _ _ := rfl
  unpack_at _ _ _ := rfl

namespace Shape.Reads

variable {P : Params} {S : Shape P}

def fetch (S : Shape P) (d : Purpose) (p : S.Input d) : S.Code (S.Answer d) :=
  get (S := S) ⟨d,p⟩

theorem fetched (T : S.Table) (d : Purpose) (p : S.Input d) :
    Returns T (fetch S d p) (T ⟨d,p⟩) := read T _

def readPad (i : S.G) (a : S.A) (v : Option P.L) : S.Code (P.L → S.I → P.L) :=
  match v with
  | none => pure 0
  | some s => do
    let m ← fetch S .pad (i,a,s)
    return fun _ => m

theorem readPad_returns (T : S.Table) (i : S.G) (a : S.A) (v : Option P.L) :
    Returns T (readPad i a v) (v.elim 0 (fun w _ => pad T i a w)) := by
  cases v with
  | none => exact done T _
  | some s => exact (fetched T .pad (i,a,s)).bind (done T _)

def firstGroup (r : S.Receiver) (i : S.G) : S.Code (Layout.Packet P.Key S.D) := do
  let A ← fetch S .matrix i
  let F ← fetch S .outer (i,r.choice i,r.z i)
  let t := P.pubKey A (r.key i) - F
  let H ← fetch S .inner (i,r.choice i,t,r.l i)
  return (t, (S.layout.view (r.choice i)).symm (r.l i, r.z i + H))

theorem firstGroup_returns (T : S.Table) (r : S.Receiver) (i : S.G) :
    Returns T (firstGroup r i) (first T r i) := by
  unfold firstGroup
  refine (fetched T .matrix i).bind ?_
  refine (fetched T .outer _).bind ?_
  refine (fetched T .inner _).bind ?_
  exact done T _

def start (r : S.Receiver) : S.Code (S.First × BitVec P.wb) := do
  let k ← gather S.enumG (firstGroup r)
  let d ← fetch S .first k
  return (k,d)

theorem start_returns (T : S.Table) (r : S.Receiver) :
    Returns T (start r) (first T r,T ⟨.first,first T r⟩) := by
  unfold start
  exact (gather_returns T _ _ (firstGroup_returns T r)).bind
    ((fetched T .first _).bind (done T _))

def key (k : S.First) (i : S.G) (a : S.A) : S.Code P.Key := do
  let H ← fetch S .inner (i,a,S.layout.inner (k i) a)
  let F ← fetch S .outer (i,a,(S.layout.view a (k i).2).2 + H)
  return (k i).1 + F

theorem key_returns (T : S.Table) (k : S.First) (i : S.G) (a : S.A) :
    Returns T (key k i a) (keys T k i a) := by
  unfold key
  refine (fetched T .inner _).bind ?_
  refine (fetched T .outer _).bind ?_
  exact done T _

variable [LocalCodec S.codec]

def prepare (s : S.Sender) (δ : P.L) (i : S.G) (a : S.A) :
    S.Code (P.L × S.codec.Extra) := do
  let J ← readPad (S := S) i a (LocalCodec.input (c := S.codec) (s.randomness i a))
  return S.codec.pack J (s.randomness i a) (fun j => s.base (S.coord (i,j)) + S.bits a j • δ)

theorem prepare_returns (T : S.Table) (s : S.Sender) (δ : P.L) (i : S.G) (a : S.A) :
    Returns T (prepare s δ i a) (encode T s δ i a) := by
  unfold prepare
  refine (readPad_returns T i a _).bind ?_
  rw [LocalCodec.pack_at (c := S.codec)]
  exact done T _

end Shape.Reads
end QromOT.BatchOT.Grouped
