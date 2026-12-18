import QromOT.Grouped.Certified.HonestSlot.Machine
import QromOT.Grouped.Certified.Honest.StateAux.Memory

/-! # X5m2 (live codes): the fixed-width codes of the live part of an honest-slot state

The part of `HonestState Sid k` that the classical steps read or write, besides the table view,
is the **live data** `Live k = (sender, first, receiver, clock, lazy cache)`. It is laid out by
one fixed-width bit code `liveCode k`, a product of

* the coins: `State.sender k`, `Wire.first k`, `State.receiver k` (the codes the reply and
  payload programs use for their index words);
* the clock `clockCode k`: a tagged sum over the six constructors of `PublicRun.Clock` (tag
  order `start, keys, replied, corrected, sent, done`), with payloads `Option Pairs × Option
  Choice` (`State.memPairs`, `State.memChoice`), `Option Pairs × Choice` and `Pairs × Choice`;
* the lazy cache `lazyCode k`: `option ((Wire.response k).prod (bitsCode (label k)))` and
  `option (flight6 …)`.

All are `UniformCode`s (`uniform_liveCode`), with an explicit default (`liveDefault`: the
default coins of the honest codes, `.start none none`, the empty cache). Every live word has the
width `(liveCode k).width` (`length_word`), polynomial in `k` (`width_liveCode`).
-/
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1600000
set_option synthInstance.maxSize 4096
namespace QromOT.BatchOT.Grouped.Lattice.Certified.HonestCert
open Cslib Cslib.Crypto.Protocols.UC Cslib.Crypto.Protocols.UC.Quantum
open Turing.MultiTapeTM ComputableInPolyTime
open QromOT.BatchOTq QromOT.BatchOT.Grouped.Shape QromOT.BatchOT.Grouped.Shape.Encoding
open QromOT.BatchOT.Grouped.Lattice.FourWay
open QromOT.BatchOT.Grouped.Lattice.Certified.Seeded
open FS.Growing
open QromOT.BatchOT.Global
open CertifiedNetworkCodecs CertifiedNetworkPorts CertifiedPartyUniform CertifiedFixedCodec
open Wire (fields)
open PublicRun (Clock)

/-! ## The clock -/

/-- Payload types of `start`, `keys`, `replied`, `corrected`, `sent`, `done`. -/
def ClockField (k : ℕ) : Fin 6 → Type :=
  ![Option (batch k).Pairs × Option (batch k).Choice, Option (batch k).Pairs × Option (batch k).Choice,
    Option (batch k).Pairs × Option (batch k).Choice, Option (batch k).Pairs × (batch k).Choice,
    (batch k).Pairs × (batch k).Choice, (batch k).Pairs × (batch k).Choice]

/-- The clock as a tagged sum. -/
def clockEquiv (k : ℕ) : Clock (batch k) ≃ Σ i, ClockField k i where
  toFun
    | .start m b => ⟨0, (m, b)⟩
    | .keys m b => ⟨1, (m, b)⟩
    | .replied m b => ⟨2, (m, b)⟩
    | .corrected m b => ⟨3, (m, b)⟩
    | .sent m b => ⟨4, (m, b)⟩
    | .done m b => ⟨5, (m, b)⟩
  invFun := fun ⟨i, x⟩ => Fin.cases
    (motive := fun i => ClockField k i → Clock (batch k)) (fun p => .start p.1 p.2)
    (Fin.cases (fun p => .keys p.1 p.2) (Fin.cases (fun p => .replied p.1 p.2)
      (Fin.cases (fun p => .corrected p.1 p.2) (Fin.cases (fun p => .sent p.1 p.2)
        (Fin.cases (fun p => .done p.1 p.2) (fun i => nomatch i)))))) i x
  left_inv := by intro x; cases x <;> rfl
  right_inv := by rintro ⟨i, x⟩; fin_cases i <;> rfl

/-- `Option Pairs × Option Choice`. -/
def openCode (k : ℕ) : BitCode (Option (batch k).Pairs × Option (batch k).Choice) :=
  (State.memPairs k).prod (State.memChoice k)

/-- `Option Pairs × Choice`. -/
def chosenCode (k : ℕ) : BitCode (Option (batch k).Pairs × (batch k).Choice) :=
  (State.memPairs k).prod (choice (batch k))

/-- `Pairs × Choice`. -/
def fixedCode (k : ℕ) : BitCode ((batch k).Pairs × (batch k).Choice) :=
  (pairs (batch k) (fields k)).prod (choice (batch k))

def clockFields (k : ℕ) : (i : Fin 6) → BitCode (ClockField k i) :=
  Fin.cases (openCode k) (Fin.cases (openCode k) (Fin.cases (openCode k)
    (Fin.cases (chosenCode k) (Fin.cases (fixedCode k) (Fin.cases (fixedCode k)
      (fun i => nomatch i))))))

/-- **The clock code.** -/
def clockCode (k : ℕ) : BitCode (Clock (batch k)) :=
  (BitCode.tagged (clockFields k)).transfer (clockEquiv k)

theorem uniform_openCode : UniformCode openCode := State.uniform_memPairs.prod State.uniform_memChoice
theorem uniform_chosenCode : UniformCode chosenCode := State.uniform_memPairs.prod State.uniform_choice
theorem uniform_fixedCode : UniformCode fixedCode := State.uniform_pairs.prod State.uniform_choice

theorem uniform_clockFields (i : Fin 6) : UniformCode (fun k => clockFields k i) := by
  fin_cases i
  · exact uniform_openCode
  · exact uniform_openCode
  · exact uniform_openCode
  · exact uniform_chosenCode
  · exact uniform_fixedCode
  · exact uniform_fixedCode

theorem uniform_clockCode : UniformCode clockCode :=
  (UniformCode.tagged uniform_clockFields).transfer clockEquiv

/-- The default open payload `(none, none)`. -/
def openDefault : DefaultWord openCode :=
  (DefaultWord.none State.uniform_pairs.width).prod (DefaultWord.none State.uniform_choice.width)

/-- **The start clock `.start none none`**, the default of the clock code. -/
def clockDefault : DefaultWord clockCode where
  val _ := .start none none
  ppt := by
    have hw : HasWidth (fun k => clockFields k 0) := (uniform_clockFields 0).width
    have hm := maxWidth_ppt (A := clockFields) fun i => (uniform_clockFields i).width
    have hpad := (bitsReplicate false).comp (unary_sub.comp (hm.prod hw))
    refine (bitsAppend (bitsAppend (const (tagWord (0 : Fin 6))) openDefault.ppt) hpad).of_enc_eq
      fun k => ?_
    refine congrArg encBits ?_
    change word (BitCode.tagged (clockFields k)) (clockEquiv k (.start none none)) = _
    exact word_tagged (A := clockFields) k 0 (none, none)

/-! ## The lazy cache -/

/-- The read reply: response and offset. -/
def replyCode (k : ℕ) : BitCode ((shape k).Response × (batch k).L) :=
  (Wire.response k).prod (bitsCode (label k))

/-- The payload code. -/
abbrev payCode (k : ℕ) : BitCode (Payload (batch k)) := flight6 (batch k) (fields k)

/-- **The lazy cache code.** -/
def lazyCode (k : ℕ) : BitCode (Lazy.Cache (shape k)) :=
  (option (replyCode k)).prod (option (payCode k))

theorem uniform_replyCode : UniformCode replyCode :=
  (UniformCode.mk Wire.width_response Wire.valid_response).prod State.uniform_label

theorem uniform_payCode : UniformCode payCode := ⟨Wire.width_flight6, Wire.valid_flight6⟩

theorem uniform_lazyCode : UniformCode lazyCode := uniform_replyCode.option.prod uniform_payCode.option

/-- The empty lazy cache. -/
def lazyDefault : DefaultWord lazyCode :=
  (DefaultWord.none uniform_replyCode.width).prod (DefaultWord.none uniform_payCode.width)

/-! ## The live data -/

/-- **The live data of a state**: coins, clock and lazy cache. -/
abbrev Live (k : ℕ) :=
  (shape k).Sender × (shape k).First × (shape k).Receiver × Clock (batch k) × Lazy.Cache (shape k)

/-- **The live code.** -/
def liveCode (k : ℕ) : BitCode (Live k) :=
  (State.sender k).prod ((Wire.first k).prod ((State.receiver k).prod
    ((clockCode k).prod (lazyCode k))))

theorem uniform_first : UniformCode Wire.first := ⟨Wire.width_first, Wire.valid_first⟩

theorem uniform_liveCode : UniformCode liveCode :=
  State.uniform_sender.prod (uniform_first.prod (State.uniform_receiver.prod
    (uniform_clockCode.prod uniform_lazyCode)))

theorem width_liveCode : HasWidth liveCode := uniform_liveCode.width

/-- The default first packet (the decoding of the all-zero word). -/
def firstDefault : DefaultWord Wire.first :=
  SimState.fullDefault (c := Wire.first) Wire.width_first Wire.full_first

/-- **The default live data.** -/
def liveDefault : DefaultWord liveCode :=
  State.senderDefault.prod (firstDefault.prod (State.receiverDefault.prod
    (clockDefault.prod lazyDefault)))

/-- **Live words normalize in uniform polynomial time.** -/
theorem liveNorm_ppt :
    ComputableInPolyTime (fun x : ℕ × List Bool =>
      word (liveCode x.1) (readWord (liveCode x.1) (liveDefault.val x.1) x.2))
      (encProd encUnary encBits) encBits :=
  normalize_ppt liveCode liveDefault.val uniform_liveCode.valid liveDefault.ppt

end QromOT.BatchOT.Grouped.Lattice.Certified.HonestCert
