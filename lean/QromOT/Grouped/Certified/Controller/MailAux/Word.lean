import QromOT.Grouped.Certified.Controller.State
import QromOT.Grouped.Certified.Codes.WireReal
import QromOT.Efficiency.Honest.PartyActivation
import CslibFrontier.Computability.Machines.Turing.MultiTape.Internal.PolyTimeListLookup

/-! # X3m: the full-corruption mailbox on words

The full-corruption controller (`C = univ`) is the pure mailbox `Shape.Encoding.route` on the
routed real port (`Wire.routedReal`: one bit selecting party (`false`) or network (`true`), then
the W2b request word). On words:

* `stateWord k s`: the normalized mailbox word `word (mailCode k) (readWord … (none, none) s)`;
* `scheduleWord k w`: the normalized schedule word of the network request `w`;
* `netStep k q m`: the network activation on a canonical schedule word `q` and a canonical
  mailbox word `m` (`read i`: the slot `mailFromSender`/`mailFromReceiver`; `deliver`: `none`;
  `inject i x`: write `some x` into the slot); exact by `netStep_exact`;
* `mailWord k w s`: the whole activation, `mailWord_ppt` its polynomial-time certificate.
-/
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1600000
set_option synthInstance.maxSize 4096

namespace QromOT.BatchOT.Grouped.Lattice.Certified.ControllerMail
open Cslib Cslib.Crypto.Protocols.UC Cslib.Crypto.Protocols.UC.Quantum
open Turing.MultiTapeTM ComputableInPolyTime
open QromOT.BatchOTq QromOT.BatchOT.Grouped.Shape QromOT.BatchOT.Grouped.Shape.Encoding
open FS.Growing
open QromOT.BatchOT.Global
open CertifiedNetworkCodecs (partyReply partyIndex option_width)
open CertifiedNetworkPorts CertifiedPartyUniform
open HonestQPTFrame (slice put slice_lift put_lift)
open FourWay.SimState (mailCode mailFromSender mailFromReceiver)
open FourWay.Wire (schedule realReply message fields)

/-! ## Word pieces -/

/-- The network reply `none` (all zeros). -/
abbrev netNone (k : ℕ) : List Bool := word (realReply k) none

/-- The party reply `none` (all zeros). -/
def partyNone (k : ℕ) : List Bool :=
  List.replicate (partyReply (batch k) (fields k)).width false

/-- The normalized mailbox word. -/
def stateWord (k : ℕ) (s : List Bool) : List Bool :=
  word (mailCode k) (readWord (mailCode k) (none, none) s)

/-- The normalized schedule word. -/
def scheduleWord (k : ℕ) (w : List Bool) : List Bool :=
  word (schedule k) (readWord (schedule k) (.read 0) w)

/-- The party bit of a schedule word (`false` for party `0`). -/
def partyBit (q : List Bool) : Bool := (q.drop 2).headD false

/-- `some x` for the message `x` carried by an `inject` schedule word. -/
def injected (k : ℕ) (q : List Bool) : List Bool :=
  true :: ((q.drop 2).drop 1).take (message k).width

/-- **The network activation** on a schedule word `q` and a mailbox word `m`. -/
def netStep (k : ℕ) (q m : List Bool) : List Bool × List Bool :=
  if decide (q.take 2 = tagWord (0 : Fin 3)) then
    (true :: (if partyBit q
      then slice m (mailFromReceiver.off k) (mailFromReceiver.field k).width
      else slice m (mailFromSender.off k) (mailFromSender.field k).width), m)
  else if decide (q.take 2 = tagWord (1 : Fin 3)) then (true :: netNone k, m)
  else (true :: netNone k, if partyBit q
      then put m (mailFromReceiver.off k) (mailFromReceiver.field k).width (injected k q)
      else put m (mailFromSender.off k) (mailFromSender.field k).width (injected k q))

/-- **The full-corruption activation** on the request word `w` and the state word `s`. -/
def mailWord (k : ℕ) (w s : List Bool) : List Bool × List Bool :=
  if w.headD false then netStep k (scheduleWord k (w.drop 1)) (stateWord k s)
  else (false :: partyNone k, stateWord k s)

/-! ## Exactness -/

theorem partyNone_exact (k : ℕ) : partyNone k = word (partyReply (batch k) (fields k)) none :=
  HonestQPTParty.noReply_exact (fields k)

theorem schedule_read (k : ℕ) (i : Fin 2) :
    word (schedule k) (.read i) = tagWord (0 : Fin 3) ++ word partyIndex i ++
      List.replicate (maxWidth (fun k => FourWay.Wire.scheduleFields k) k - 1) false := by
  rw [FourWay.Wire.schedule, FourWay.Wire.word_transfer]
  exact word_tagged (A := fun k => FourWay.Wire.scheduleFields k) k (0 : Fin 3) i

theorem schedule_deliver (k : ℕ) (i : Fin 2) :
    word (schedule k) (.deliver i) = tagWord (1 : Fin 3) ++ word partyIndex i ++
      List.replicate (maxWidth (fun k => FourWay.Wire.scheduleFields k) k - 1) false := by
  rw [FourWay.Wire.schedule, FourWay.Wire.word_transfer]
  exact word_tagged (A := fun k => FourWay.Wire.scheduleFields k) k (1 : Fin 3) i

theorem schedule_inject (k : ℕ) (i : Fin 2) (x : (shape k).Message) :
    word (schedule k) (.inject i x) = tagWord (2 : Fin 3) ++
      (word partyIndex i ++ word (message k) x) ++
      List.replicate (maxWidth (fun k => FourWay.Wire.scheduleFields k) k -
        (1 + (message k).width)) false := by
  rw [FourWay.Wire.schedule, FourWay.Wire.word_transfer]
  rw [show FourWay.Wire.scheduleEquiv k (.inject i x) = ⟨(2 : Fin 3), (i, x)⟩ from rfl]
  rw [word_tagged (A := fun k => FourWay.Wire.scheduleFields k) k (2 : Fin 3) (i, x)]
  have hp : word (FourWay.Wire.scheduleFields k 2) (i, x) =
      word partyIndex i ++ word (message k) x :=
    word_prod partyIndex (message k) (i, x)
  rw [hp]
  rfl

private theorem tag_take (t : Fin 3) (r : List Bool) : (tagWord t ++ r).take 2 = tagWord t := by
  fin_cases t <;> rfl

private theorem tag_drop (t : Fin 3) (r : List Bool) : (tagWord t ++ r).drop 2 = r := by
  fin_cases t <;> rfl

private theorem party_head (i : Fin 2) (r : List Bool) :
    (word partyIndex i ++ r).headD false = decide (i = 1) := by
  fin_cases i <;> rfl

private theorem party_length (i : Fin 2) : (word partyIndex i).length = 1 := length_word _ _

theorem realReply_some (k : ℕ) (x : (shape k).Message) :
    word (realReply k) (some x) = true :: word (message k) x := by
  rw [FourWay.Wire.realReply, HonestQPTFrame.word_some, HonestQPTFrame.tag, option_width, length_word]
  simp

theorem netStep_exact (k : ℕ) (q : (shape k).Schedule) (m : Encoding.Mail (shape k)) :
    netStep k (word (schedule k) q) (word (mailCode k) m) =
      (true :: word (realReply k) (route q m).1, word (mailCode k) (route q m).2) := by
  have h10 : tagWord (1 : Fin 3) ≠ tagWord (0 : Fin 3) := by decide
  have h20 : tagWord (2 : Fin 3) ≠ tagWord (0 : Fin 3) := by decide
  have h21 : tagWord (2 : Fin 3) ≠ tagWord (1 : Fin 3) := by decide
  have hs := mailFromSender.slice_word k m
  have hr := mailFromReceiver.slice_word k m
  cases q with
  | read i =>
    rw [schedule_read, List.append_assoc]
    simp only [netStep, partyBit, tag_take, tag_drop, party_head, decide_true, ite_true]
    fin_cases i
    · simp only [Fin.zero_eta, Fin.isValue, zero_ne_one, decide_false, Bool.false_eq_true,
        ite_false, route, ite_true]
      rw [hs]; rfl
    · simp only [Fin.mk_one, Fin.isValue, decide_true, ite_true, route, one_ne_zero, ite_false]
      rw [hr]; rfl
  | deliver i =>
    rw [schedule_deliver, List.append_assoc]
    simp only [netStep, tag_take, h10, decide_false, Bool.false_eq_true, ite_false,
      decide_true, ite_true, route]
  | inject i x =>
    rw [schedule_inject, List.append_assoc]
    have hinj : injected k (tagWord (2 : Fin 3) ++ ((word partyIndex i ++ word (message k) x) ++
        List.replicate (maxWidth (fun k => FourWay.Wire.scheduleFields k) k -
          (1 + (message k).width)) false)) = word (realReply k) (some x) := by
      rw [realReply_some, injected, tag_drop, List.append_assoc,
        List.drop_left' (party_length i), List.take_left' (length_word (message k) x)]
    simp only [netStep, partyBit, tag_take, tag_drop, h20, h21, decide_false,
      Bool.false_eq_true, ite_false, hinj]
    fin_cases i
    · simp only [Fin.zero_eta, Fin.isValue, route, ite_true]
      refine Prod.ext rfl ?_
      exact mailFromSender.put_word k m (some x)
    · simp only [Fin.mk_one, Fin.isValue, route, one_ne_zero, ite_false]
      refine Prod.ext rfl ?_
      exact mailFromReceiver.put_word k m (some x)

/-! ## Polynomial time -/

theorem mailWord_ppt {α : Type} {input : α ↪ List Bool} {k : α → ℕ} {w s : α → List Bool}
    (hk : ComputableInPolyTime k input encUnary) (hw : ComputableInPolyTime w input encBits)
    (hs : ComputableInPolyTime s input encBits) :
    ComputableInPolyTime (fun a => mailWord (k a) (w a) (s a)) input (encProd encBits encBits) := by
  have hm : ComputableInPolyTime (fun a => stateWord (k a) (s a)) input encBits := by
    have hks : ComputableInPolyTime (fun a => (k a, s a)) input encSizedWord := hk.prod hs
    have h := (normalize_ppt mailCode (fun _ => (none, none)) FourWay.SimState.valid_mailCode
      FourWay.SimState.mailDefault.ppt).comp hks
    simp only [Function.comp_def] at h
    unfold stateWord
    exact h
  have hq : ComputableInPolyTime (fun a => scheduleWord (k a) ((w a).drop 1)) input encBits := by
    have hkw : ComputableInPolyTime (fun a => (k a, (w a).drop 1)) input encSizedWord :=
      hk.prod (bitsDropWithInput hw (const 1))
    have h := (normalize_ppt schedule (fun _ => .read 0) FourWay.Wire.valid_schedule
      FourWay.Wire.default_schedule_ppt).comp hkw
    simp only [Function.comp_def] at h
    unfold scheduleWord
    exact h
  have hnone : ComputableInPolyTime (fun a => netNone (k a)) input encBits := by
    have h := FourWay.Wire.default_realReply_ppt.comp hk
    simp only [Function.comp_def] at h
    exact h
  have hparty : ComputableInPolyTime (fun a => partyNone (k a)) input encBits := by
    have h := (bitsReplicate false).comp (FourWay.Wire.width_partyReply.comp hk)
    simp only [Function.comp_def] at h
    unfold partyNone
    exact h
  have hb : ComputableInPolyTime
      (fun a => partyBit (scheduleWord (k a) ((w a).drop 1))) input encBool := by
    have h := (headD (encA := encBool) (encL := encBits) false).comp (bitsDropWithInput hq (const 2))
    simp only [Function.comp_def] at h
    unfold partyBit
    exact h
  have hi : ComputableInPolyTime
      (fun a => injected (k a) (scheduleWord (k a) ((w a).drop 1))) input encBits := by
    have hW : ComputableInPolyTime (fun a => (message (k a)).width) input encUnary := by
      have h := FourWay.Wire.width_message.comp hk
      simp only [Function.comp_def] at h
      exact h
    have h := bitsCons (const true) (bitsTakeWithInput (bitsDropWithInput
      (bitsDropWithInput hq (const 2)) (const 1)) hW)
    unfold injected
    exact h
  have ht := bitsTakeWithInput hq (const 2)
  have hread := hb.ite (mailFromReceiver.slice_ppt hk hm) (mailFromSender.slice_ppt hk hm)
  have hput := hb.ite (mailFromReceiver.put_ppt hk hm hi) (mailFromSender.put_ppt hk hm hi)
  have hnet := (decide_eq' ht (const (tagWord (0 : Fin 3)))).ite
    ((bitsCons (const true) hread).prod hm)
    ((decide_eq' ht (const (tagWord (1 : Fin 3)))).ite ((bitsCons (const true) hnone).prod hm)
      ((bitsCons (const true) hnone).prod hput))
  have hall := ((headD (encA := encBool) (encL := encBits) false).comp hw).ite hnet ((bitsCons (const false) hparty).prod hm)
  simp only [Function.comp_def] at hall
  unfold mailWord netStep
  exact hall

end QromOT.BatchOT.Grouped.Lattice.Certified.ControllerMail
