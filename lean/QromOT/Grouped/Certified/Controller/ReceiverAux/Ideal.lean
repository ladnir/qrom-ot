import QromOT.Grouped.Certified.Controller.Ideal
import QromOT.Grouped.Certified.Controller.MailAux.Word
import QromOT.Grouped.Certified.Compile.Programs.SimReads
import QromOT.Grouped.Certified.Compile.Programs.Network

/-! # X3h1: the ideal calls of the corrupt-receiver branch on words

The corrupt-receiver simulator (`Sim.receiver`) makes four kinds of ideal calls. Their request
words (`Controller/Ideal.lean`: `routedIdeal.request k n`, one word query each) and replies:

* `submitW k Lw hw`: the programming batch `[⟨⟨.bind, L⟩, h⟩]` (`submitW_exact`): tag bits
  `true, true`, then the delimited entry word (fetch word of the `.bind` address, the answer word
  of `h`, zero padding; `setupEntry_eq`, `answer_valueWord`);
* `statusReq`, `deliverReq`: the backdoor `query` and `deliver` (constant words);
* `chooseW k σw`, `queryW k`: the receiver's `choose σ` and `query` party requests
  (`chooseW_exact`, `queryW_exact`; the padding is fixed by the request width);
* `selW k raw`: the output `selectedPost k raw` that `Sim.selected` reads from the reply word to
  the query (`selW_exact`, polynomial time `selW_ppt`);
* `recW`: the word of the selected choice `recover s u` (`recW_exact`, `recW_lift`).
-/
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1600000
set_option synthInstance.maxSize 4096
namespace QromOT.BatchOT.Grouped.Lattice.FourWay.CtrlReceiver
open Cslib Cslib.Quantum Cslib.Crypto Cslib.Probability Cslib.Crypto.Protocols.UC
open Cslib.Crypto.Protocols.UC.Quantum
open QromOT.BatchOTq QromOT.BatchOT.Grouped.Shape QromOT.BatchOT.Grouped.Shape.Encoding
open FS.Growing Certified
open Turing.MultiTapeTM ComputableInPolyTime
open QromOT.BatchOT.Global.CertifiedNetworkPorts (word readWord)
open QromOT.BatchOT.Global.CertifiedNetworkCodecs (partyRequest partyReply batchInput choice output
  option)
open QromOT.BatchOT.Global.CertifiedPartyUniform (tagWord word_prod length_word)
open QromOT.BatchOT.Global.CertifiedNetworkIdeal (backdoor)
open Cslib.Encoding (delimit)

/-! ## The programming batch -/

/-- The request word of `submit [⟨⟨.bind, L⟩, h⟩]` from the words of `L` and `h`. -/
def submitW (k : ℕ) (Lw hw : List Bool) : List Bool :=
  true :: true :: delimit (@addressOf Unit formatSession () .bind (k, Lw) ++ hw ++
    List.replicate (answerSize k - (answerCode k .bind).width) false)

theorem submitW_exact (k : ℕ) (L : (shape k).Body) (h : BitVec (batch k).wb) :
    submitW k (word (Wire.body k) L) (word (bvCode (batch k).wb) h) =
      routedIdeal.request k (.inr (.inr [⟨⟨.bind, L⟩, h⟩]) : Sim.Net (shape k)) := by
  change _ = true :: true :: encList (setupEntry k) [⟨⟨.bind, L⟩, h⟩]
  have he : encList (setupEntry k) [⟨⟨.bind, L⟩, h⟩] =
      delimit (setupEntry k ⟨⟨.bind, L⟩, h⟩) := by simp [encList]
  rw [he, setupEntry_eq, answer_valueWord, ← addressOf_fetchWord, submitW, List.append_assoc]
  rfl

theorem submitW_lift {I : Type} {e : I ↪ List Bool} {k : I → ℕ} {Lw hw : I → List Bool}
    (hk : ComputableInPolyTime k e encUnary) (hL : ComputableInPolyTime Lw e encBits)
    (hh : ComputableInPolyTime hw e encBits) :
    ComputableInPolyTime (fun x => submitW (k x) (Lw x) (hw x)) e encBits := by
  have ha := (fetchAddress_ppt .bind).comp (hk.prod hL)
  have hz := (bitsReplicate false).comp
    (unary_sub' (answerSize_ppt.comp hk) ((answerWidth .bind).comp hk))
  have hd := ComputableInPolyTime.delimit.comp (bitsAppend (bitsAppend ha hh) hz)
  exact bitsCons (const true) (bitsCons (const true) hd)

/-! ## Backdoor calls -/

/-- The backdoor status query. -/
abbrev statusReq : List Bool := true :: false :: word backdoor .query

/-- The backdoor delivery signal. -/
abbrev deliverReq : List Bool := true :: false :: word backdoor .deliver

/-! ## Party requests of the receiver -/

private def InField (k : ℕ) : Fin 3 → Type := ![(batch k).Pairs, (batch k).Choice, Unit]

private def inCode (k : ℕ) : (i : Fin 3) → BitCode (InField k i) :=
  Fin.cases (QromOT.BatchOT.Global.CertifiedNetworkCodecs.pairs (batch k) (Wire.fields k))
    (Fin.cases (choice (batch k)) (Fin.cases BitCode.unit (fun i => nomatch i)))

theorem replicate_of_length (pre w : List Bool) (p W : ℕ)
    (hw : w = pre ++ List.replicate p false) (hl : w.length = W) :
    w = pre ++ List.replicate (W - pre.length) false := by
  subst hw
  simp only [List.length_append, List.length_replicate] at hl
  congr 2
  omega

/-- The request word of the receiver's `choose σ` from the word of `σ`. -/
def chooseW (k : ℕ) (σw : List Bool) : List Bool :=
  [false, true, true, false] ++ σw ++ List.replicate
    ((partyRequest (batch k) (Wire.fields k)).width - (3 + (choice (batch k)).width)) false

theorem chooseW_exact (k : ℕ) (σ : (batch k).Choice) :
    chooseW k (word (choice (batch k)) σ) =
      routedIdeal.request k (.inl (1, .choose σ) : Sim.Net (shape k)) := by
  change _ = false :: word (partyRequest (batch k) (Wire.fields k)) (1, .choose σ)
  have h0 : word (partyRequest (batch k) (Wire.fields k)) (1, .choose σ) =
      [true] ++ word (BitCode.tagged (inCode k)) ⟨1, σ⟩ := by
    rw [partyRequest, word_prod, NetworkAux.partyIndex_word]
    rfl
  rw [QromOT.BatchOT.Global.CertifiedPartyUniform.word_tagged_single] at h0
  have h1 := replicate_of_length ([true] ++ tagWord (1 : Fin 3) ++ word (choice (batch k)) σ) _ _ _
    (by rw [h0]; simp only [List.append_assoc]; rfl)
    (length_word (partyRequest (batch k) (Wire.fields k)) (1, .choose σ))
  rw [h1, chooseW]
  have ht : tagWord (1 : Fin 3) = [true, false] := by decide
  simp only [ht, List.length_append, length_word, List.length_cons, List.length_nil]
  simp only [List.cons_append, List.nil_append]

theorem chooseW_lift {I : Type} {e : I ↪ List Bool} {k : I → ℕ} {σw : I → List Bool}
    (hk : ComputableInPolyTime k e encUnary) (hσ : ComputableInPolyTime σw e encBits) :
    ComputableInPolyTime (fun x => chooseW (k x) (σw x)) e encBits :=
  bitsAppend (bitsAppend (const _) hσ) ((bitsReplicate false).comp
    (unary_sub' (Wire.width_partyRequest.comp hk)
      (unary_add' (const 3) (State.uniform_choice.width.comp hk))))

/-- The request word of the receiver's output query. -/
def queryW (k : ℕ) : List Bool :=
  [false, true, false, true] ++
    List.replicate ((partyRequest (batch k) (Wire.fields k)).width - 3) false

theorem queryW_exact (k : ℕ) :
    queryW k = routedIdeal.request k (.inl (1, .query) : Sim.Net (shape k)) := by
  change _ = false :: word (partyRequest (batch k) (Wire.fields k)) (1, .query)
  have h0 : word (partyRequest (batch k) (Wire.fields k)) (1, .query) =
      [true] ++ word (BitCode.tagged (inCode k)) ⟨2, ()⟩ := by
    rw [partyRequest, word_prod, NetworkAux.partyIndex_word]
    rfl
  rw [QromOT.BatchOT.Global.CertifiedPartyUniform.word_tagged_single] at h0
  have h1 := replicate_of_length ([true] ++ tagWord (2 : Fin 3)) _ _ _
    (by rw [h0]; rfl)
    (length_word (partyRequest (batch k) (Wire.fields k)) (1, .query))
  rw [h1, queryW]
  have ht : tagWord (2 : Fin 3) = [false, true] := by decide
  simp only [ht, List.length_append, List.length_cons, List.length_nil]
  rfl

theorem queryW_ppt : ComputableInPolyTime queryW encUnary encBits :=
  bitsAppend (const _) ((bitsReplicate false).comp
    (unary_sub' Wire.width_partyRequest (const 3)))

/-! ## The selected output -/

/-- The output of a decoded party reply (`0` unless delivered). -/
def selOpt {k : ℕ} : Option (OTOutput (batch k).Output) → (batch k).Output
  | some (.delivered x) => x
  | _ => 0

theorem selectedOf_inl {k : ℕ} (r : Option (OTOutput (batch k).Output)) :
    selectedOf (k := k) (.inl r) = selOpt r := by
  rcases r with _ | (_ | _) <;> rfl

theorem selectedPost_eq (k : ℕ) (raw : List Bool) :
    selectedPost k raw = if raw.headD false then 0 else
      selOpt (readWord (partyReply (batch k) (Wire.fields k)) none raw.tail) := by
  rcases raw with _ | ⟨_ | _, xs⟩
  · exact selectedOf_inl _
  · exact selectedOf_inl _
  · rfl

/-- The word of the zero output. -/
def zeroW (k : ℕ) : List Bool := List.replicate (output (batch k) (Wire.fields k)).width false

theorem zeroW_exact (k : ℕ) : word (output (batch k) (Wire.fields k)) 0 = zeroW k := by
  change word ((bitsCode (n k)).pi (n k)) 0 = _
  rw [zeroW, word_pi]
  have hz : ∀ j : Fin (n k), word (bitsCode (n k)) ((0 : (batch k).Output) j) =
      List.replicate (n k) false := by
    intro j
    rw [LayoutKernel.word_bits]
    exact List.eq_replicate_iff.mpr ⟨List.length_ofFn, fun b hb => by
      obtain ⟨t, rfl⟩ := List.mem_ofFn.mp hb
      rfl⟩
  simp only [hz, List.ofFn_const, List.flatten_replicate_replicate]
  congr 1
  change n k * n k = n k * (bitsCode (n k)).width
  rw [LayoutKernel.bits_width']

theorem zeroW_ppt : ComputableInPolyTime zeroW encUnary encBits :=
  (bitsReplicate false).comp State.uniform_output.width

/-- The output of a normalized party reply word. -/
def optOutW (k : ℕ) (w : List Bool) : List Bool :=
  if w.headD false && w.tail.headD false then w.drop 2 else zeroW k

theorem optOutW_exact (k : ℕ) (r : Option (OTOutput (batch k).Output)) :
    optOutW k (word (partyReply (batch k) (Wire.fields k)) r) =
      word (output (batch k) (Wire.fields k)) (selOpt r) := by
  rcases r with _ | (x | _)
  · rw [← ControllerMail.partyNone_exact, optOutW, ControllerMail.partyNone,
      Wire.partyReply_width', show 2 + n k * n k = n k * n k + 1 + 1 by omega]
    exact (zeroW_exact k).symm
  · change optOutW k (word (option _) (some _)) = _
    rw [NetworkAux.opt_some, Wire.word_transfer]
    change optOutW k (true :: word (option (output (batch k) (Wire.fields k))) (some x)) = _
    rw [NetworkAux.opt_some]
    rfl
  · change optOutW k (word (option _) (some _)) = _
    rw [NetworkAux.opt_some, Wire.word_transfer]
    change optOutW k (true :: word (option (output (batch k) (Wire.fields k))) none) = _
    rw [QromOT.BatchOT.Global.CertifiedPartyUniform.option_none_word, optOutW,
      Nat.add_comm 1]
    exact (zeroW_exact k).symm

/-- **The selected output on the reply word.** -/
def selW (k : ℕ) (raw : List Bool) : List Bool :=
  if raw.headD false then zeroW k else
    optOutW k (word (partyReply (batch k) (Wire.fields k))
      (readWord (partyReply (batch k) (Wire.fields k)) none raw.tail))

theorem selW_exact (k : ℕ) (raw : List Bool) :
    selW k raw = word (output (batch k) (Wire.fields k)) (selectedPost k raw) := by
  rw [selW, selectedPost_eq]
  split
  · exact (zeroW_exact k).symm
  · exact optOutW_exact k _

theorem selW_ppt : ComputableInPolyTime (fun x : ℕ × List Bool => selW x.1 x.2)
    (encProd encUnary encBits) encBits := by
  have hk := ComputableInPolyTime.fst encUnary encBits
  have hw := ComputableInPolyTime.snd encUnary encBits
  have hnone : ComputableInPolyTime
      (fun k => word (partyReply (batch k) (Wire.fields k)) none) encUnary encBits :=
    ((bitsReplicate false).comp Wire.width_partyReply).of_enc_eq fun k =>
      congrArg encBits (ControllerMail.partyNone_exact k).symm
  have hn := (QromOT.BatchOT.Global.CertifiedPartyUniform.normalize_ppt
    (fun k => partyReply (batch k) (Wire.fields k)) (fun _ => none) Wire.valid_partyReply'
    hnone).comp (hk.prod ((tail (encA := encBool)).comp hw))
  have hh : ComputableInPolyTime (fun w : List Bool => w.headD false) encBits encBool := headD false
  have hopt : ComputableInPolyTime (fun x : ℕ × List Bool =>
      optOutW x.1 (word (partyReply (batch x.1) (Wire.fields x.1))
        (readWord (partyReply (batch x.1) (Wire.fields x.1)) none x.2.tail)))
      (encProd encUnary encBits) encBits := by
    unfold optOutW
    exact ((hh.comp hn).bool_and' (hh.comp ((tail (encA := encBool)).comp hn))).ite
      (bitsDropWithInput hn (const 2)) (zeroW_ppt.comp hk)
  exact (hh.comp hw).ite (zeroW_ppt.comp hk) hopt

/-! ## The selected choice -/

/-- The word of `recover s u` from the correction halves and the base labels. -/
def recW (k : ℕ) (u1w u2w basew : List Bool) : List Bool :=
  (List.range (n k)).flatMap fun j => [SimReadsAux.recBit k u1w u2w basew j]

theorem recW_exact (k : ℕ) (s : (shape k).Sender) (u : Correction (batch k)) :
    recW k (word (gridCode (n k) (n k)) u.1) (word (choice (batch k)) u.2)
        (word (LinearWord.labelsCode k) s.base) = word (choice (batch k)) (recover s u) := by
  refine BodyAux.pi_flatMap _ (recover s u) _ fun j => ?_
  rw [SimReadsAux.recBit_exact]
  exact (LayoutKernel.bit_word _).symm

theorem recW_lift {I : Type} {e : I ↪ List Bool} {k : I → ℕ} {u1w u2w basew : I → List Bool}
    (hk : ComputableInPolyTime k e encUnary) (hu1 : ComputableInPolyTime u1w e encBits)
    (hu2 : ComputableInPolyTime u2w e encBits) (hbase : ComputableInPolyTime basew e encBits) :
    ComputableInPolyTime (fun x => recW (k x) (u1w x) (u2w x) (basew x)) e encBits := by
  have p := ComputableInPolyTime.fst e encUnary
  have j := ComputableInPolyTime.snd e encUnary
  have hr := SimReadsAux.recBit_ppt (hk.comp p) (hu1.comp p) (hu2.comp p) (hbase.comp p) j
  exact BodyAux.loop_ppt (n_ppt.comp hk) (bitsCons hr (const []))

end QromOT.BatchOT.Grouped.Lattice.FourWay.CtrlReceiver
