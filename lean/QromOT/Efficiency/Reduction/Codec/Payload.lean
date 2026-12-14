import QromOT.Efficiency.Reduction.Codec.PayloadEntry

namespace QromOT.BatchOT.Global.CertifiedFixedCodec

open Cslib Cslib.Crypto.Protocols.UC.Quantum
open QromOT.BatchOTq AuthenticatedLayout CertifiedNetworkCodecs CertifiedNetworkPorts
open HonestQPTState (TapeFields rows)
open HonestQPTPayload HonestQPTField
open HonestQPTFrame (FieldWidths)
open HonestQPTFirst (LocalWidths)
open Turing.MultiTapeTM ComputableInPolyTime

variable {Sid : Type} [Session Sid] {F : ℕ → Params}
  {T : ∀ k, TapeFields (F k)} {D : ∀ k, Fields (F k)}

def fixedPayload {X : Type} (sid : Sid) (eval : X → Word → Word) (x : X)
    (A : Algebra F D) (B : Crypto F D T) (k : ℕ) (seed branch labels salt cipher : Word) : Word :=
  ((List.range (F k).n).map fun j => fixedPayloadEntry sid eval x A B k j seed branch labels salt cipher).flatten

theorem fixedPayload_lift {X Y : Type} {enc : X ↪ Word} {i : Y ↪ Word}
    (sid : Sid) {eval : X → Word → Word}
    (he : ComputableInPolyTime (Function.uncurry eval) (encProd enc encBits) encBits)
    (A : Algebra F D) (B : Crypto F D T) (w : FieldWidths F D T) (wa : LocalWidths F)
    (aw : ComputableInPolyTime (fun k => GlobalLayout.addressBits (F k) Sid) encUnary encUnary)
    (nw : ComputableInPolyTime (fun k => (F k).w) encUnary encUnary)
    {x : Y → X} {k : Y → ℕ} {seed branch labels salt cipher : Y → Word}
    (hx : ComputableInPolyTime x i enc) (hk : ComputableInPolyTime k i encUnary)
    (hs : ComputableInPolyTime seed i encBits) (hb : ComputableInPolyTime branch i encBits)
    (hl : ComputableInPolyTime labels i encBits) (ht : ComputableInPolyTime salt i encBits)
    (hc : ComputableInPolyTime cipher i encBits) :
    ComputableInPolyTime (fun y => fixedPayload sid eval (x y) A B (k y)
      (seed y) (branch y) (labels y) (salt y) (cipher y)) i encBits := by
  let p := fst i encUnary
  let j := snd i encUnary
  exact bitsFlatten (mapWithInput (ComputableInPolyTime.range.comp (w.n.comp hk))
    (f := fun y l => fixedPayloadEntry sid eval (x y) A B (k y) l (seed y) (branch y)
      (labels y) (salt y) (cipher y))
    (fixedPayloadEntry_lift sid he A B w wa aw nw (hx.comp p) (hk.comp p) j
      (hs.comp p) (hb.comp p) (hl.comp p) (ht.comp p) (hc.comp p)))

theorem fixedPayload_exact {X : Type} (sid : Sid) (eval : X → Word → Word)
    (A : Algebra F D) (B : Crypto F D T) (k : ℕ) (x : X) (tab : Sid → FixedTables.Tables (F k))
    (exactEval : ∀ a : Key (F k), eval x (List.ofFn (encodeAddress sid a)) =
      List.ofFn (encodeAnswer (Sid := Sid) a (readTables tab (sid,a))))
    (r : RecvCoins (F k)) (σ : (F k).Choice) (labels : (F k).Row → (F k).L) (Y : (F k).Flight6) :
    fixedPayload sid eval x A B k (word (D k).outSeed r.ab) (word (choice (F k)) σ)
      (word (rows (F k) (F k).labCode) labels) (word (F k).outSaltCode Y.1)
      (word (pairs (F k) (D k)) Y.2) = word (output (F k) (D k)) (outVector k (tab sid).main r σ labels Y) := by
  unfold fixedPayload output
  rw [List.map_range_eq_ofFn,SimQPT.packed_vector (D k).message (outVector k (tab sid).main r σ labels Y)]
  congr 1
  simp only [List.finRange,List.map_ofFn]
  congr 1
  funext j
  exact fixedPayloadEntry_exact sid eval A B k x tab exactEval j r σ labels Y

end QromOT.BatchOT.Global.CertifiedFixedCodec
