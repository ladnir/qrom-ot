import QromOT.Grouped.Certified.HonestSlot.WordsAux.Party
import QromOT.Grouped.Certified.HonestSlot.WordsAux.Ask
import QromOT.Grouped.Certified.Compile.Kernel.LinearAux.Rows
import QromOT.Grouped.Certified.Compile.Kernel.LayoutAux.Words
import QromOT.Grouped.Certified.Controller.PassiveAux.Tail

/-! # X5w (correction): the slots of a live word and the lazy correction on words

* `senderW`, `firstW`, `recvW` and the coin slots `baseW`, `chW`, `matW` of a live word
  (`*_word`);
* `effW`: the labels `eff s.base (fun _ => δ) (bit b)` row by row (`effW_exact`);
* **`corrWW`** (`corrWW_exact`): the correction `Lazy.corr` from the live word, the reply word and
  the choice word;
* `Rword` (`Rword_word`): the cached reply, else the read reply; `payOpt` (`payOpt_word`): the
  payload option word of the cache;
* `sigW`, `mW` (`sigW_word`, `mW_word`): the shown choice and pairs `Lazy.pick`.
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
open QromOT.BatchOT.Global
open CertifiedNetworkCodecs CertifiedNetworkPorts CertifiedPartyUniform
open HonestQPTFrame (slice slice_lift)
open FS.Growing
open FS.Asym.Narrow.Overlay.Sender.Delivery (branchBit)
open Wire (fields)
open PublicRun (Clock)

/-! ### The slots of a live word -/

theorem live_nest {k : ℕ} (l : Live k) :
    word (liveCode k) l = word (State.sender k) l.1 ++ (word (Wire.first k) l.2.1 ++
      (word (State.receiver k) l.2.2.1 ++ (word (clockCode k) l.2.2.2.1 ++
        word (lazyCode k) l.2.2.2.2))) := by
  rw [liveCode, word_prod, word_prod, word_prod, word_prod]

/-- The sender word of a live word. -/
def senderW (k : ℕ) (lw : List Bool) : List Bool := lw.take (State.sender k).width

/-- The first packet word of a live word. -/
def firstW (k : ℕ) (lw : List Bool) : List Bool :=
  slice lw (State.sender k).width (Wire.first k).width

/-- The receiver word of a live word. -/
def recvW (k : ℕ) (lw : List Bool) : List Bool :=
  slice lw ((State.sender k).width + (Wire.first k).width) (State.receiver k).width

theorem senderW_word {k : ℕ} (l : Live k) : senderW k (word (liveCode k) l) = word (State.sender k) l.1 := by
  rw [senderW, live_nest]; exact List.take_left' (length_word _ _)

theorem firstW_word {k : ℕ} (l : Live k) : firstW k (word (liveCode k) l) = word (Wire.first k) l.2.1 := by
  rw [firstW, live_nest]
  have h := slice_mid (word (State.sender k) l.1) (word (Wire.first k) l.2.1)
    (word (State.receiver k) l.2.2.1 ++ (word (clockCode k) l.2.2.2.1 ++
      word (lazyCode k) l.2.2.2.2)) (State.sender k).width (length_word _ _)
  rwa [length_word] at h

theorem recvW_word {k : ℕ} (l : Live k) :
    recvW k (word (liveCode k) l) = word (State.receiver k) l.2.2.1 := by
  rw [recvW, live_nest]
  have h := slice_third (word (State.sender k) l.1) (word (Wire.first k) l.2.1)
    (word (State.receiver k) l.2.2.1) (word (clockCode k) l.2.2.2.1 ++
      word (lazyCode k) l.2.2.2.2) ((State.sender k).width + (Wire.first k).width)
    (by rw [length_word, length_word])
  rwa [length_word] at h

/-- The base labels word of a live word. -/
def baseW (k : ℕ) (lw : List Bool) : List Bool :=
  slice (senderW k lw) (State.sndSlotBase.off k) (State.sndSlotBase.field k).width

/-- The receiver choice word of a live word. -/
def chW (k : ℕ) (lw : List Bool) : List Bool :=
  slice (recvW k lw) (State.rcvSlotChoice.off k) (State.rcvSlotChoice.field k).width

/-- The receiver output seed word of a live word. -/
def matW (k : ℕ) (lw : List Bool) : List Bool :=
  slice (recvW k lw) (State.rcvSlotMatrix.off k) (State.rcvSlotMatrix.field k).width

theorem baseW_word {k : ℕ} (l : Live k) :
    baseW k (word (liveCode k) l) = word (LinearWord.labelsCode k) l.1.base := by
  rw [baseW, senderW_word]; exact State.sndSlotBase.slice_word k l.1

theorem chW_word {k : ℕ} (l : Live k) :
    chW k (word (liveCode k) l) = word (State.rcvChoice k) l.2.2.1.choice := by
  rw [chW, recvW_word]; exact State.rcvSlotChoice.slice_word k l.2.2.1

theorem matW_word {k : ℕ} (l : Live k) :
    matW k (word (liveCode k) l) = word (gridCode (n k) (n k)) l.2.2.1.matrix := by
  rw [matW, recvW_word]; exact State.rcvSlotMatrix.slice_word k l.2.2.1

/-! ### The labels and the correction -/

theorem choice_bit (k : ℕ) (b : Fin (n k) → Layout.Digit) (p : (batch k).Row) :
    (word (State.rcvChoice k) b).getD p.val false = branchBit (bit (S := shape k) b p) := by
  obtain ⟨⟨g, j⟩, rfl⟩ := (index k).surjective p
  have hv : ((index k) (g, j)).val = 2 * g.val + j.val := by
    have h0 : ((index k) (g, j)).val = (finProdFinEquiv (g, j) : ℕ) := rfl
    rw [h0, finProdFinEquiv_apply_val]
    dsimp only
    omega
  have h := LayoutKernel.getD_pi (bitsCode 2) b g j.val
    (by rw [LayoutKernel.bits_width']; exact j.isLt)
  rw [LayoutKernel.bits_width'] at h
  rw [hv]
  refine h.trans ?_
  change (word (bitsCode 2) (b g)).getD j.val false =
    branchBit (b ((index k).symm (index k (g, j))).1 ((index k).symm (index k (g, j))).2)
  rw [Equiv.symm_apply_apply]
  exact LayoutKernel.getD_bits (b g) j

/-- **The labels `eff base (fun _ => δ) (bit b)`** from the base word, the choice word and the
offset word. -/
def effW (k : ℕ) (bw cw dw : List Bool) : List Bool :=
  (List.range (rawRows k)).flatMap fun p =>
    LinearWord.maskAddWord (blockAt (label k) bw p) (cw.getD p false) dw

private theorem pi_flatMap' {X : Type} (c : BitCode X) {m : ℕ} (v : Fin m → X) (f : ℕ → List Bool)
    (hf : ∀ j : Fin m, f j = word c (v j)) :
    (List.range m).flatMap f = word (c.pi m) v := by
  rw [QromOT.BatchOT.Global.SimQPT.packed_vector, List.flatMap_def, List.map_range_eq_ofFn,
    ← List.ofFn_eq_map]
  exact congrArg _ (congrArg List.ofFn (funext hf))

theorem effW_exact (k : ℕ) (base : (batch k).Row → (batch k).L) (b : Fin (n k) → Layout.Digit)
    (δ : (batch k).L) :
    effW k (word (LinearWord.labelsCode k) base) (word (State.rcvChoice k) b)
        (word (bitsCode (label k)) δ) =
      word (LinearWord.labelsCode k) (eff base (fun _ => δ) (bit (S := shape k) b)) := by
  refine pi_flatMap' (bitsCode (label k)) _ _ fun p => ?_
  have h1 : blockAt (label k) (word (LinearWord.labelsCode k) base) p =
      word (bitsCode (label k)) (base p) := LinearWord.blockAt_bits base p
  rw [h1, choice_bit k b p]
  exact LinearWord.maskAddWord_exact (base p) (bit (S := shape k) b p) δ

theorem replyTake {k : ℕ} (R : (shape k).Response × (batch k).L) :
    (word (replyCode k) R).take (Wire.response k).width = word (Wire.response k) R.1 := by
  rw [replyCode, word_prod]; exact List.take_left' (length_word _ _)

theorem replyDrop {k : ℕ} (R : (shape k).Response × (batch k).L) :
    (word (replyCode k) R).drop (Wire.response k).width = word (bitsCode (label k)) R.2 := by
  rw [replyCode, word_prod]; exact List.drop_left' (length_word _ _)

/-- **The correction word** from the live word, the reply word and the choice word. -/
def corrWW (k : ℕ) (lw rw σw : List Bool) : List Bool :=
  LinearWord.correctWord k (matW k lw) σw
    (effW k (baseW k lw) (chW k lw) (rw.drop (Wire.response k).width))

theorem corrWW_exact {k : ℕ} (l : Live k) (R : (shape k).Response × (batch k).L)
    (σ : (batch k).Choice) :
    corrWW k (word (liveCode k) l) (word (replyCode k) R) (word (choice (batch k)) σ) =
      word (flight5 (batch k) (fields k)) (Lazy.corr l.1 l.2.2.1.choice l.2.2.1.matrix R.2 σ) := by
  rw [corrWW, matW_word, baseW_word, chW_word, replyDrop, effW_exact]
  exact LinearWord.correctWord_exact k l.2.2.1 σ _

/-! ### The cache and the shown choice -/

theorem head_append_opt {X : Type} (c : BitCode X) (x : Option X) (rest : List Bool) :
    (word (option c) x ++ rest).headD false = x.isSome := by
  have h : 0 < (word (option c) x).length := by rw [length_word, option_width]; omega
  obtain ⟨a, t, ht⟩ := List.exists_cons_of_length_pos h
  rw [← NetworkAux.opt_head c x, ht]; rfl

/-- The reply: cached, else read. -/
def Rword (k : ℕ) (zw rw : List Bool) : List Bool :=
  if zw.headD false then (zw.take (1 + (replyCode k).width)).drop 1 else rw

theorem Rword_word {k : ℕ} (c : Lazy.Cache (shape k)) (r : (shape k).Response × (batch k).L) :
    Rword k (word (lazyCode k) c) (word (replyCode k) r) = word (replyCode k) (c.1.getD r) := by
  obtain ⟨co, po⟩ := c
  rw [Rword, lazyCode, word_prod, head_append_opt]
  cases co with
  | none => rfl
  | some R =>
    simp only [Option.isSome_some, ↓reduceIte, Option.getD_some]
    rw [List.take_left' (by rw [length_word, option_width]), NetworkAux.opt_some]
    rfl

/-- The payload option word of a cache word. -/
def payOpt (k : ℕ) (zw : List Bool) : List Bool := zw.drop (1 + (replyCode k).width)

theorem payOpt_word {k : ℕ} (c : Lazy.Cache (shape k)) :
    payOpt k (word (lazyCode k) c) = word (option (payCode k)) c.2 := by
  rw [payOpt, lazyCode, word_prod]; exact List.drop_left' (by rw [length_word, option_width])

/-- The shown choice word. -/
def sigW (fake : Bool) (k : ℕ) (bo : List Bool) : List Bool :=
  if fake then List.replicate (cW k) false
  else if bo.headD false then bo.drop 1 else List.replicate (cW k) false

/-- The shown pairs word. -/
def mW (fake : Bool) (k : ℕ) (mo : List Bool) : List Bool :=
  if fake then List.replicate (pW k) false
  else if mo.headD false then mo.drop 1 else List.replicate (pW k) false

theorem sigW_word (fake : Bool) {k : ℕ} (b : Option (batch k).Choice) (M : (batch k).Pairs) :
    sigW fake k (word (State.memChoice k) b) =
      word (choice (batch k)) (Lazy.pick fake (b.getD 0) M).1 := by
  cases fake
  · cases b with
    | none =>
      simp only [sigW, Lazy.pick, Bool.false_eq_true, ↓reduceIte, head_memChoice,
        Option.isSome_none, Option.getD_none]
      exact (ControllerPassive.choice_zero k).symm
    | some σ =>
      simp only [sigW, Lazy.pick, Bool.false_eq_true, ↓reduceIte, head_memChoice,
        Option.isSome_some, Option.getD_some]
      rw [show State.memChoice k = option (choice (batch k)) from rfl, NetworkAux.opt_some]
      rfl
  · simp only [sigW, Lazy.pick, ↓reduceIte]
    exact (ControllerPassive.choice_zero k).symm

theorem mW_word (fake : Bool) {k : ℕ} (σ : (batch k).Choice) (m : Option (batch k).Pairs) :
    mW fake k (word (State.memPairs k) m) =
      word (pairs (batch k) (fields k)) (Lazy.pick fake σ (m.getD 0)).2 := by
  cases fake
  · cases m with
    | none =>
      simp only [mW, Lazy.pick, Bool.false_eq_true, ↓reduceIte, head_memPairs,
        Option.isSome_none, Option.getD_none]
      exact (ControllerPassive.pairs_zero k).symm
    | some M =>
      simp only [mW, Lazy.pick, Bool.false_eq_true, ↓reduceIte, head_memPairs,
        Option.isSome_some, Option.getD_some]
      rw [show State.memPairs k = option (pairs (batch k) (fields k)) from rfl,
        NetworkAux.opt_some]
      rfl
  · simp only [mW, Lazy.pick, ↓reduceIte]
    exact (ControllerPassive.pairs_zero k).symm

/-! ### Polynomial time -/

section Lift
variable {X : Type} {enc : X ↪ List Bool} {κ : X → ℕ} (hk : ComputableInPolyTime κ enc encUnary)
  {lw : X → List Bool} (hl : ComputableInPolyTime lw enc encBits)
include hk

theorem effW_ppt {bw cw dw : X → List Bool} (hb : ComputableInPolyTime bw enc encBits)
    (hc : ComputableInPolyTime cw enc encBits) (hd : ComputableInPolyTime dw enc encBits) :
    ComputableInPolyTime (fun x => effW (κ x) (bw x) (cw x) (dw x)) enc encBits := by
  have p := fst enc encUnary
  have j := snd enc encUnary
  have hL := label_ppt.comp (hk.comp p)
  have hblk := bitsTakeWithInput (bitsDropWithInput (hb.comp p) (unary_mul' j hL)) hL
  have hf := LinearWord.maskAddWord_ppt hblk (bitsGetDWithInput (hc.comp p) j false) (hd.comp p)
  exact flatMapToBitsWithInput (ComputableInPolyTime.range.comp (Wire.rawRows_ppt.comp hk)) hf

include hl

theorem senderW_ppt : ComputableInPolyTime (fun x => senderW (κ x) (lw x)) enc encBits :=
  bitsTakeWithInput hl (State.width_sender.comp hk)

theorem firstW_ppt : ComputableInPolyTime (fun x => firstW (κ x) (lw x)) enc encBits :=
  slice_lift hl (State.width_sender.comp hk) (Wire.width_first.comp hk)

theorem recvW_ppt : ComputableInPolyTime (fun x => recvW (κ x) (lw x)) enc encBits :=
  slice_lift hl (unary_add' (State.width_sender.comp hk) (Wire.width_first.comp hk))
    (State.width_receiver.comp hk)

theorem baseW_ppt : ComputableInPolyTime (fun x => baseW (κ x) (lw x)) enc encBits :=
  State.sndSlotBase.slice_ppt hk (senderW_ppt hk hl)

theorem chW_ppt : ComputableInPolyTime (fun x => chW (κ x) (lw x)) enc encBits :=
  State.rcvSlotChoice.slice_ppt hk (recvW_ppt hk hl)

theorem matW_ppt : ComputableInPolyTime (fun x => matW (κ x) (lw x)) enc encBits :=
  State.rcvSlotMatrix.slice_ppt hk (recvW_ppt hk hl)

theorem corrWW_ppt {rw σw : X → List Bool} (hr : ComputableInPolyTime rw enc encBits)
    (hσ : ComputableInPolyTime σw enc encBits) :
    ComputableInPolyTime (fun x => corrWW (κ x) (lw x) (rw x) (σw x)) enc encBits :=
  LinearWord.correctWord_ppt hk (matW_ppt hk hl) hσ (effW_ppt hk (baseW_ppt hk hl) (chW_ppt hk hl)
    (bitsDropWithInput hr (Wire.width_response.comp hk)))

omit hl

theorem Rword_ppt {zw rw : X → List Bool} (hz : ComputableInPolyTime zw enc encBits)
    (hr : ComputableInPolyTime rw enc encBits) :
    ComputableInPolyTime (fun x => Rword (κ x) (zw x) (rw x)) enc encBits := by
  have hh : ComputableInPolyTime (fun x => (zw x).headD false) enc encBool := (headD false).comp hz
  exact hh.ite (bitsDropWithInput (bitsTakeWithInput hz (unary_add' (const 1)
    (uniform_replyCode.width.comp hk))) (const 1)) hr

theorem payOpt_ppt {zw : X → List Bool} (hz : ComputableInPolyTime zw enc encBits) :
    ComputableInPolyTime (fun x => payOpt (κ x) (zw x)) enc encBits :=
  bitsDropWithInput hz (unary_add' (const 1) (uniform_replyCode.width.comp hk))

theorem sigW_ppt (fake : Bool) {bo : X → List Bool} (hb : ComputableInPolyTime bo enc encBits) :
    ComputableInPolyTime (fun x => sigW fake (κ x) (bo x)) enc encBits := by
  have hh : ComputableInPolyTime (fun x => (bo x).headD false) enc encBool := (headD false).comp hb
  have hz := (bitsReplicate false).comp (cW_ppt.comp hk)
  have hf : ComputableInPolyTime (fun _ : X => fake) enc encBool := const fake
  exact hf.ite hz (hh.ite (bitsDropWithInput hb (const 1)) hz)

theorem mW_ppt (fake : Bool) {mo : X → List Bool} (hm : ComputableInPolyTime mo enc encBits) :
    ComputableInPolyTime (fun x => mW fake (κ x) (mo x)) enc encBits := by
  have hh : ComputableInPolyTime (fun x => (mo x).headD false) enc encBool := (headD false).comp hm
  have hz := (bitsReplicate false).comp (pW_ppt.comp hk)
  have hf : ComputableInPolyTime (fun _ : X => fake) enc encBool := const fake
  exact hf.ite hz (hh.ite (bitsDropWithInput hm (const 1)) hz)

end Lift

end QromOT.BatchOT.Grouped.Lattice.Certified.HonestCert
