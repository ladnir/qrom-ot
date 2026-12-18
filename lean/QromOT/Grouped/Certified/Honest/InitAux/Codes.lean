import QromOT.Grouped.Certified.Sample.Init
import QromOT.Grouped.Certified.Honest.State

/-! # X2i: the initial memory word as the coin word followed by a fixed suffix

The honest machines' tape codes (`State.receiver`, `State.sender`, X2s) and the coin codes
(`Sample.recvCode`, `Sample.sendCode`, X2a) write the same words (`receiver_word`,
`sender_word`). The receiver codes are equal (`receiver_eq`). The sender codes differ only in
presentation: in both, the label difference `δ` is stored without its first bit (`odd_eq`), and
the pairs of offsets and of encryption tapes indexed by `ZMod 2` are written in the order
`0, 1` (`SimQPT.both` against `BitCode.pi 2`, `word_both`).

The initial memory `memOf k (r, s)` lays out the coin pair first and the seven remaining
fields at their initial values after it (`memOf_word`): its word is the coin word followed by
the word of `restDefault`, which is computable in polynomial time from `k`.
-/
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1600000
set_option synthInstance.maxSize 4096
namespace QromOT.BatchOT.Grouped.Lattice.FourWay.State
open Cslib Cslib.Crypto.Protocols.UC Cslib.Crypto.Protocols.UC.Quantum
open Turing.MultiTapeTM ComputableInPolyTime
open QromOT.BatchOTq QromOT.BatchOT.Grouped.Shape
open FS.Growing
open QromOT.BatchOT.Global
open CertifiedNetworkCodecs CertifiedNetworkPorts CertifiedPartyUniform CertifiedFixedCodec

/-! ## The tape codes against the coin codes -/

/-- The word of a pair. -/
theorem word_pair {X Y : Type} (a : BitCode X) (b : BitCode Y) (x : X) (y : Y) :
    word (a.prod b) (x, y) = word a x ++ word b y := List.ofFn_fin_append _ _

/-- The receiver tape code of X2s is the coin code of X2a. -/
theorem receiver_eq (k : ℕ) : receiver k = Sample.recvCode k := rfl

/-- The receiver tape code of X2s writes the coin word of X2a. -/
theorem receiver_word (k : ℕ) (r : (shape k).Receiver) :
    word (receiver k) r = word (Sample.recvCode k) r := by rw [receiver_eq]

/-- Both codes of the label difference drop its first bit. -/
theorem odd_eq (k : ℕ) : odd k = Sample.diffCode k := rfl

/-- A pair indexed by `ZMod 2` is written in the order `0, 1`. -/
theorem word_both {X : Type} (c : BitCode X) (f : ZMod 2 → X) :
    word (SimQPT.both c) f = word (c.pi 2) f := rfl

/-- A tuple of pairs indexed by `ZMod 2`, as `word_both`. -/
theorem word_pi_both {X : Type} (c : BitCode X) (m : ℕ) (f : Fin m → ZMod 2 → X) :
    word ((SimQPT.both c).pi m) f = word ((c.pi 2).pi m) f := rfl

/-- The sender tape code of X2s writes the coin word of X2a. -/
theorem sender_word (k : ℕ) (s : (shape k).Sender) :
    word (sender k) s = word (Sample.sendCode k) s := by
  change word (senderTuple k) (s.base, s.difference, s.salt, s.offsets, s.coins, s.randomness,
      s.finalSalt) =
    word (Sample.sendTuple k) (s.base, s.difference, s.salt, s.offsets, s.coins, s.randomness,
      s.finalSalt)
  rw [senderTuple, Sample.sendTuple]
  simp only [word_pair]
  erw [word_pair, word_pair, word_pair, word_pair, word_pair, word_pair]
  rw [sndOffsets, sndCoins, word_both, word_pi_both, odd_eq]
  rfl

/-! ## The memory word after the coin pair -/

/-- The seven memory fields after the two tapes. -/
abbrev RestTuple (k : ℕ) :=
  Option (batch k).Choice × Option (batch k).Pairs × Phase (batch k) × Option (batch k).L ×
    Bool × Option (shape k).Message × Option (shape k).Message

/-- Their codes side by side (the tail of `memoryTuple`). -/
def restCode (k : ℕ) : BitCode (RestTuple k) :=
  (memChoice k).prod ((memPairs k).prod ((phase k).prod ((memDelta k).prod ((memSent k).prod
    ((memMail k).prod (memMail k))))))

/-- The initial values of the seven fields (no inputs, phase `start`, no `delta`, nothing
sent, empty mailboxes); their word is computable from `k`. -/
def restDefault : DefaultWord restCode :=
  (DefaultWord.none uniform_choice.width).prod ((DefaultWord.none uniform_pairs.width).prod
    (phaseDefault.prod ((DefaultWord.none uniform_label.width).prod
      ((DefaultWord.ofConst BitCode.bool false).prod ((DefaultWord.none Wire.width_message).prod
        (DefaultWord.none Wire.width_message))))))

/-- The memory word is the coin word of its tapes followed by the word of the other fields. -/
theorem memory_split (k : ℕ) (m : (shape k).Memory) :
    word (memoryCode k) m = word (Sample.coinsCode k) (m.r, m.s) ++
      word (restCode k) (m.choice, m.pairs, m.phase, m.delta, m.sent, m.fromSender,
        m.fromReceiver) := by
  have h : memoryTuple k = (receiver k).prod ((sender k).prod (restCode k)) := rfl
  rw [memoryCode, Wire.word_transfer, h]
  change word ((receiver k).prod ((sender k).prod (restCode k)))
    (m.r, m.s, (m.choice, m.pairs, m.phase, m.delta, m.sent, m.fromSender, m.fromReceiver)) = _
  rw [word_pair, word_pair, Sample.coinsCode, word_pair, receiver_word, sender_word,
    List.append_assoc]

/-- **The initial memory word** is the coin word followed by the fixed word of `restDefault`. -/
theorem memOf_word (k : ℕ) (rs : (shape k).Receiver × (shape k).Sender) :
    word (memoryCode k) (Sample.memOf k rs) =
      word (Sample.coinsCode k) rs ++ word (restCode k) (restDefault.val k) := by
  have h1 : ((Sample.memOf k rs).r, (Sample.memOf k rs).s) = rs := rfl
  have h2 : ((Sample.memOf k rs).choice, (Sample.memOf k rs).pairs, (Sample.memOf k rs).phase,
      (Sample.memOf k rs).delta, (Sample.memOf k rs).sent, (Sample.memOf k rs).fromSender,
      (Sample.memOf k rs).fromReceiver) = restDefault.val k := rfl
  rw [memory_split, h1, h2]

end QromOT.BatchOT.Grouped.Lattice.FourWay.State
