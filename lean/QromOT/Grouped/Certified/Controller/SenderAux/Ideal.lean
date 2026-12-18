import QromOT.Grouped.Certified.Controller.ReceiverAux.Ideal

/-! # X3h2: the ideal calls of the corrupt-sender branch on words, and the D0 programs

The corrupt-sender simulator (`Sim.sender`) makes, besides the backdoor status query
(`statusReq`) and delivery signal (`deliverReq`) of X3h1, three kinds of ideal calls:

* the programming batch `submit (Encoding.writes k z K)` of the simulated first message: its request
  word is the `writesReq` field of the D0 bundle `SenderPrograms`;
* the abort signal `abortReq` (constant word);
* the sender's `send m` party request, `sendW k mw` from the word of `m` (`sendW_exact`, polynomial
  time `sendW_lift`).

**`SenderPrograms`** is the explicit argument of the branch for what needs D0 (`FOUR-WAY-PLAN3.md`
section 4, rule: an unlanded input is an explicit argument): X1s2's `Compiled.inspect`, for every
fetcher with the canonical gather orders, and the request word of `submit (Encoding.writes k z K)`
(the bank writes in the fixed order of D0's `enumIndex`). Both are stated against the names
`Reads.inspect` and `Encoding.writes`, so the bundle is provable once D0 lands.
-/
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1600000
set_option synthInstance.maxSize 4096
namespace QromOT.BatchOT.Grouped.Lattice.FourWay.CtrlSender
open Cslib Cslib.Quantum Cslib.Crypto Cslib.Probability Cslib.Crypto.Protocols.UC
open Cslib.Crypto.Protocols.UC.Quantum
open QromOT.BatchOTq QromOT.BatchOT.Grouped.Shape QromOT.BatchOT.Grouped.Shape.Encoding
open FS.Growing Certified
open Turing.MultiTapeTM ComputableInPolyTime
open QromOT.BatchOT.Global.CertifiedNetworkPorts (word readWord)
open QromOT.BatchOT.Global.CertifiedNetworkCodecs (partyRequest batchInput choice pairs option)
open QromOT.BatchOT.Global.CertifiedPartyUniform (tagWord word_prod length_word)
open QromOT.BatchOT.Global.CertifiedNetworkIdeal (backdoor)

/-! ## The D0 programs -/

/-- **The D0 inputs of the corrupt-sender branch** (X1s2 and the bank-write order of D0).

* `inspect`: `Reads.inspect K r d R`, compiled for every fetcher `F` with the canonical gather
  orders, every polynomial-time parameter `κ` and arguments with polynomial-time code words (the
  key coins in the tape code `SimReadsAux.coinsCode`, the receiver block in `State.receiver`, the
  digest in `bvCode`, the response in `Wire.response`); output `option` of the `deliver` stage
  payload code `SimState.deliverCode`.
* `writesReq`: the request word of the programming batch `submit (Encoding.writes f z K)`, from
  `k` and the words of `f` (`Wire.first`), `z` (`Sample.maskCode`, the tape code) and `K`
  (`SimReadsAux.keysCode`, the output code of X1s1's `Compiled.publicKeys`). -/
structure SenderPrograms : Type 1 where
  inspect : ∀ {Op : Type} [DecidableEq Op] {α : Type} {i : α ↪ List Bool} {κ : α → ℕ}
    (F : Fetcher Op i κ) (_hF : F.Orders) (_hκ : ComputableInPolyTime κ i encUnary)
    (K : (a : α) → (shape (κ a)).G → (shape (κ a)).A → (batch (κ a)).KeyCoins)
    (_hK : ComputableInPolyTime (fun a => word (SimReadsAux.coinsCode (κ a)) (K a)) i encBits)
    (r : (a : α) → (shape (κ a)).Receiver)
    (_hr : ComputableInPolyTime (fun a => word (State.receiver (κ a)) (r a)) i encBits)
    (d : (a : α) → BitVec (batch (κ a)).wb)
    (_hd : ComputableInPolyTime (fun a => word (bvCode (batch (κ a)).wb) (d a)) i encBits)
    (R : (a : α) → (shape (κ a)).Response)
    (_hR : ComputableInPolyTime (fun a => word (Wire.response (κ a)) (R a)) i encBits),
    Compiled F (fun a => option (SimState.deliverCode (κ a)))
      (fun a => Reads.inspect (K a) (r a) (d a) (R a))
  writesReq : ℕ × (List Bool × (List Bool × List Bool)) → List Bool
  writesReq_ppt : ComputableInPolyTime writesReq
    (encProd encUnary (encProd encBits (encProd encBits encBits))) encBits
  writesReq_exact : ∀ (k : ℕ) (f : (shape k).First) (z : (shape k).Masks) (K : (shape k).Keys),
    writesReq (k, word (Wire.first k) f, word (Sample.maskCode k) z,
        word (SimReadsAux.keysCode k) K) =
      routedIdeal.request k (.inr (.inr (Encoding.writes f z K)) : Sim.Net (shape k))

/-! ## Backdoor calls -/

/-- The backdoor abort signal. -/
abbrev abortReq : List Bool := true :: false :: word backdoor .abort

/-! ## The sender's party request -/

private def InField (k : ℕ) : Fin 3 → Type := ![(batch k).Pairs, (batch k).Choice, Unit]

private def inCode (k : ℕ) : (i : Fin 3) → BitCode (InField k i) :=
  Fin.cases (QromOT.BatchOT.Global.CertifiedNetworkCodecs.pairs (batch k) (Wire.fields k))
    (Fin.cases (choice (batch k)) (Fin.cases BitCode.unit (fun i => nomatch i)))

/-- The request word of the sender's `send m` from the word of `m`. -/
def sendW (k : ℕ) (mw : List Bool) : List Bool :=
  [false, false, false, false] ++ mw ++ List.replicate
    ((partyRequest (batch k) (Wire.fields k)).width - (3 + (pairs (batch k) (Wire.fields k)).width))
    false

theorem sendW_exact (k : ℕ) (m : (batch k).Pairs) :
    sendW k (word (pairs (batch k) (Wire.fields k)) m) =
      routedIdeal.request k (.inl (0, .send m) : Sim.Net (shape k)) := by
  change _ = false :: word (partyRequest (batch k) (Wire.fields k)) (0, .send m)
  have h0 : word (partyRequest (batch k) (Wire.fields k)) (0, .send m) =
      [false] ++ word (BitCode.tagged (inCode k)) ⟨0, m⟩ := by
    rw [partyRequest, word_prod, NetworkAux.partyIndex_word]
    rfl
  rw [QromOT.BatchOT.Global.CertifiedPartyUniform.word_tagged_single] at h0
  have h1 := CtrlReceiver.replicate_of_length
    ([false] ++ tagWord (0 : Fin 3) ++ word (pairs (batch k) (Wire.fields k)) m) _ _ _
    (by rw [h0]; simp only [List.append_assoc]; rfl)
    (length_word (partyRequest (batch k) (Wire.fields k)) (0, .send m))
  rw [h1, sendW]
  have ht : tagWord (0 : Fin 3) = [false, false] := by decide
  simp only [ht, List.length_append, length_word, List.length_cons, List.length_nil]
  simp only [List.cons_append, List.nil_append]

theorem sendW_lift {I : Type} {e : I ↪ List Bool} {k : I → ℕ} {mw : I → List Bool}
    (hk : ComputableInPolyTime k e encUnary) (hm : ComputableInPolyTime mw e encBits) :
    ComputableInPolyTime (fun x => sendW (k x) (mw x)) e encBits :=
  bitsAppend (bitsAppend (const _) hm) ((bitsReplicate false).comp
    (unary_sub' (Wire.width_partyRequest.comp hk)
      (unary_add' (const 3) (State.uniform_pairs.width.comp hk))))

end QromOT.BatchOT.Grouped.Lattice.FourWay.CtrlSender
