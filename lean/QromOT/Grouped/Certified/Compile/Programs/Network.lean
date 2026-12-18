import QromOT.Grouped.Certified.Compile.Programs.NetworkAux.Receiver

/-! # X1n: the four-way real network activation, compiled

`Shape.network C q st` (`Grouped/Schedule.lean`) at `shape k` dispatches on the schedule:
deliver to an honest party runs its step, `read` returns a mailbox, `inject` by a corrupted
party stores the message and runs the other party's step if it is honest. By the routing
`network_eq` it has three leaves:

* `netSender C q`: `Shape.senderStep (netMem C q st)`;
* `netReceiver C q`: `Shape.receiverStep (netStart q) (netMem C q st)`;
* otherwise `pure (netOut q st, netMem C q st)`.

`netMem` stores an injected message of a corrupted party (and is `st` otherwise); `netOut` is the
mailbox read by `read`. All four are word functions of the corruption bits, the schedule word
and the memory word (`netSenderW`, ..., exact on canonical words: `netSenderW_word`, ...). Every
case that matches nothing is `pure (none, st)`.

**Interface** (FOUR-WAY-PLAN3.md §4.1, row X1n; statement of `audit/a3/Gather.lean` with the
sub-programs bundled in `Programs F`, `NetworkAux/Programs.lean`):

```
Compiled.network F (hF : F.Orders) (P : Programs F) hκ C hC q hq st hst :
  Compiled F (fun a => (Wire.realReply (κ a)).prod (memoryCodeX2.code (κ a)))
    (fun a => network (C a) (q a) (st a))
```

and the corollaries `Compiled.senderStep F hF hκ P m hm`, `Compiled.receiverStep F hF hκ P m hm b
hb` (`NetworkAux/Sender.lean`, `NetworkAux/Receiver.lean`). The output is
`(reply word, memory word)`, the order of `qWordHandleDep`. The consumer forms (X2h `NetCompiled`,
X4m1 `NetProgram`) are elaborated in `NetworkAux/Test.lean`.
-/
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1600000
set_option synthInstance.maxSize 4096

namespace QromOT.BatchOT.Grouped.Lattice.Certified
open Cslib Cslib.Crypto.Protocols.UC Cslib.Crypto.Protocols.UC.Quantum
open Turing.MultiTapeTM ComputableInPolyTime
open QromOT.BatchOTq QromOT.BatchOT.Grouped.Shape QromOT.BatchOT.Grouped.Shape.Encoding
open QromOT.BatchOT.Global
open CertifiedNetworkCodecs (option)
open CertifiedNetworkPorts (word)
open CertifiedPartyUniform (word_prod tagWord)
open FS.Growing FourWay

namespace NetworkAux
open HonestQPTFrame (slice put)
open FourWay.State (memoryCode memFromSender memFromReceiver)

/-! ## Routing -/

section Typed
variable {k : ℕ}

/-- The sender runs: delivery to an honest sender, or injection by a corrupted receiver into an
honest sender. -/
def netSender (C : Finset (Fin 2)) : (shape k).Schedule → Bool
  | .deliver i => decide (i = 0) && !decide (0 ∈ C)
  | .inject i _ => decide (i = 1) && decide (1 ∈ C) && !decide (0 ∈ C)
  | .read _ => false

/-- The receiver runs: delivery to an honest receiver, or injection by a corrupted sender into an
honest receiver. -/
def netReceiver (C : Finset (Fin 2)) : (shape k).Schedule → Bool
  | .deliver i => decide (i = 1) && !decide (1 ∈ C)
  | .inject i _ => decide (i = 0) && decide (0 ∈ C) && !decide (1 ∈ C)
  | .read _ => false

/-- The receiver may start: only on delivery. -/
def netStart : (shape k).Schedule → Bool
  | .deliver _ => true
  | _ => false

/-- The reply when no party runs: the mailbox on `read`, else `none`. -/
def netOut (q : (shape k).Schedule) (st : (shape k).Memory) : Option (shape k).Message :=
  match q with
  | .read i => if i = 0 then st.fromSender else st.fromReceiver
  | _ => none

/-- The memory after an injection by a corrupted party (unchanged otherwise). -/
def netMem (C : Finset (Fin 2)) (q : (shape k).Schedule) (st : (shape k).Memory) :
    (shape k).Memory :=
  match q with
  | .inject i m =>
    if i ∈ C then (if i = 0 then {st with fromSender := some m} else {st with fromReceiver := some m})
    else st
  | _ => st

/-- **The network activation by its three leaves.** -/
theorem network_eq (C : Finset (Fin 2)) (q : (shape k).Schedule) (st : (shape k).Memory) :
    Shape.network C q st =
      if netSender C q = true then Shape.senderStep (netMem C q st) else
      if netReceiver C q = true then Shape.receiverStep (netStart q) (netMem C q st) else
      pure (netOut q st, netMem C q st) := by
  rcases q with i | i | ⟨i, m⟩ <;> fin_cases i <;> by_cases h0 : (0 : Fin 2) ∈ C <;>
    by_cases h1 : (1 : Fin 2) ∈ C <;>
    simp [Shape.network, netSender, netReceiver, netStart, netOut, netMem, h0, h1]

end Typed

/-! ## Routing on words -/

/-- `netSender` from the corruption bits and the schedule word. -/
def netSenderW (c₀ c₁ : Bool) (qw : List Bool) : Bool :=
  (schedIs 1 qw && !schedBit qw && !c₀) || (schedIs 2 qw && schedBit qw && c₁ && !c₀)

/-- `netReceiver` from the corruption bits and the schedule word. -/
def netReceiverW (c₀ c₁ : Bool) (qw : List Bool) : Bool :=
  (schedIs 1 qw && schedBit qw && !c₁) || (schedIs 2 qw && !schedBit qw && c₀ && !c₁)

/-- `netOut` from the schedule word and the memory word. -/
def netOutW (k : ℕ) (qw mw : List Bool) : List Bool :=
  if schedIs 0 qw then (if schedBit qw then rd memFromReceiver k mw else rd memFromSender k mw)
  else List.replicate (Wire.realReply k).width false

/-- `netMem` from the corruption bits, the schedule word and the memory word. -/
def netMemW (k : ℕ) (c₀ c₁ : Bool) (qw mw : List Bool) : List Bool :=
  if schedIs 2 qw && (if schedBit qw then c₁ else c₀) then
    (if schedBit qw then wr memFromReceiver k mw (true :: schedMsg k qw)
      else wr memFromSender k mw (true :: schedMsg k qw))
  else mw

section Exact
variable {k : ℕ} (C : Finset (Fin 2)) (q : (shape k).Schedule) (st : (shape k).Memory)

theorem mail_some (m : (shape k).Message) :
    true :: word (Wire.message k) m = word (Wire.realReply k) (some m) := (opt_some _ _).symm

theorem netSenderW_word :
    netSenderW (decide (0 ∈ C)) (decide (1 ∈ C)) (word (Wire.schedule k) q) = netSender C q := by
  rcases q with i | i | ⟨i, m⟩ <;>
    simp only [sched_deliver, sched_read, sched_inject, netSenderW, schedIs_tag, schedBit_tag] <;>
    fin_cases i <;> by_cases h0 : (0 : Fin 2) ∈ C <;> by_cases h1 : (1 : Fin 2) ∈ C <;>
    simp [netSender, h0, h1]

theorem netReceiverW_word :
    netReceiverW (decide (0 ∈ C)) (decide (1 ∈ C)) (word (Wire.schedule k) q) =
      netReceiver C q := by
  rcases q with i | i | ⟨i, m⟩ <;>
    simp only [sched_deliver, sched_read, sched_inject, netReceiverW, schedIs_tag, schedBit_tag] <;>
    fin_cases i <;> by_cases h0 : (0 : Fin 2) ∈ C <;> by_cases h1 : (1 : Fin 2) ∈ C <;>
    simp [netReceiver, h0, h1]

theorem netStartW_word : schedIs 1 (word (Wire.schedule k) q) = netStart q := by
  rcases q with i | i | ⟨i, m⟩ <;>
    simp only [sched_deliver, sched_read, sched_inject, schedIs_tag] <;> rfl

theorem netOutW_word :
    netOutW k (word (Wire.schedule k) q) (word (memoryCode k) st) =
      word (Wire.realReply k) (netOut q st) := by
  rcases q with i | i | ⟨i, m⟩ <;>
    simp only [sched_deliver, sched_read, sched_inject, netOutW, schedIs_tag, schedBit_tag] <;>
    fin_cases i <;> simp [netOut, rd_fs, rd_fr, mail_none]

theorem netMemW_word :
    netMemW k (decide (0 ∈ C)) (decide (1 ∈ C)) (word (Wire.schedule k) q) (word (memoryCode k) st) =
      word (memoryCode k) (netMem C q st) := by
  rcases q with i | i | ⟨i, m⟩
  · simp only [sched_deliver, netMemW, schedIs_tag]; simp [netMem]
  · simp only [sched_read, netMemW, schedIs_tag]; simp [netMem]
  · simp only [netMemW, schedMsg_inject, mail_some]
    simp only [sched_inject, schedIs_tag, schedBit_tag]
    fin_cases i <;> by_cases h0 : (0 : Fin 2) ∈ C <;> by_cases h1 : (1 : Fin 2) ∈ C <;>
      simp [netMem, h0, h1, wr_fs, wr_fr]

end Exact

section Lift
variable {I : Type} {e : I ↪ List Bool} {k : I → ℕ} (hk : ComputableInPolyTime k e encUnary)
  {c₀ c₁ : I → Bool} (hc₀ : ComputableInPolyTime c₀ e encBool)
  (hc₁ : ComputableInPolyTime c₁ e encBool) {qw mw : I → List Bool}
  (hq : ComputableInPolyTime qw e encBits) (hmw : ComputableInPolyTime mw e encBits)

include hq in
theorem schedIs_lift (j : Fin 3) : ComputableInPolyTime (fun x => schedIs j (qw x)) e encBool :=
  decide_eq' (bitsTakeWithInput hq (const 2)) (const (tagWord j))

include hq in
theorem schedBit_lift : ComputableInPolyTime (fun x => schedBit (qw x)) e encBool :=
  bitsGetDWithInput hq (const 2) false

include hc₀ hc₁ hq in
theorem netSenderW_lift : ComputableInPolyTime (fun x => netSenderW (c₀ x) (c₁ x) (qw x)) e encBool :=
  (((schedIs_lift hq 1).bool_and' (bool_not.comp (schedBit_lift hq))).bool_and'
    (bool_not.comp hc₀)).bool_or'
    ((((schedIs_lift hq 2).bool_and' (schedBit_lift hq)).bool_and' hc₁).bool_and'
      (bool_not.comp hc₀))

include hc₀ hc₁ hq in
theorem netReceiverW_lift :
    ComputableInPolyTime (fun x => netReceiverW (c₀ x) (c₁ x) (qw x)) e encBool :=
  (((schedIs_lift hq 1).bool_and' (schedBit_lift hq)).bool_and' (bool_not.comp hc₁)).bool_or'
    ((((schedIs_lift hq 2).bool_and' (bool_not.comp (schedBit_lift hq))).bool_and' hc₀).bool_and'
      (bool_not.comp hc₁))

include hk hq hmw in
theorem netOutW_lift : ComputableInPolyTime (fun x => netOutW (k x) (qw x) (mw x)) e encBits :=
  (schedIs_lift hq 0).ite ((schedBit_lift hq).ite (rd_lift hk memFromReceiver hmw)
    (rd_lift hk memFromSender hmw)) (mailNone_lift hk)

include hk hc₀ hc₁ hq hmw in
theorem netMemW_lift :
    ComputableInPolyTime (fun x => netMemW (k x) (c₀ x) (c₁ x) (qw x) (mw x)) e encBits := by
  have hmsg : ComputableInPolyTime (fun x => true :: schedMsg (k x) (qw x)) e encBits :=
    (bitsAppend (const [true]) (bitsTakeWithInput (bitsDropWithInput hq (const 3))
      (Wire.width_message.comp hk))).of_enc_eq fun _ => rfl
  exact ((schedIs_lift hq 2).bool_and' ((schedBit_lift hq).ite hc₁ hc₀)).ite
    ((schedBit_lift hq).ite (wr_lift hk memFromReceiver hmw hmsg)
      (wr_lift hk memFromSender hmw hmsg)) hmw

end Lift

end NetworkAux

open NetworkAux

/-! ## The compiled network activation -/

section Compile
variable {Op : Type} [DecidableEq Op] {α : Type} {i : α ↪ List Bool} {κ : α → ℕ}

/-- **X1n: one network activation of the four-way real protocol, compiled**, over the
corruption set, the schedule and the memory, for every fetcher with the canonical gather orders
and every family of sub-programs `P`. Output `(reply, memory)`. -/
def Compiled.network (F : Fetcher Op i κ) (hF : F.Orders) (P : Programs F)
    (hκ : ComputableInPolyTime κ i encUnary)
    (C : α → Finset (Fin 2)) (hC : ComputableInPolyTime C i (encFinite (Finset (Fin 2))))
    (q : (a : α) → (shape (κ a)).Schedule)
    (hq : ComputableInPolyTime (fun a => word (Wire.schedule (κ a)) (q a)) i encBits)
    (st : (a : α) → (shape (κ a)).Memory)
    (hst : ComputableInPolyTime (fun a => word (memoryCodeX2.code (κ a)) (st a)) i encBits) :
    Compiled F (fun a => (Wire.realReply (κ a)).prod (memoryCodeX2.code (κ a)))
      (fun a => Shape.network (C a) (q a) (st a)) :=
  have hc₀ : ComputableInPolyTime (fun a => decide (0 ∈ C a)) i encBool :=
    (ComputableInPolyTime.of_finite (fun C : Finset (Fin 2) => decide (0 ∈ C))).comp hC
  have hc₁ : ComputableInPolyTime (fun a => decide (1 ∈ C a)) i encBool :=
    (ComputableInPolyTime.of_finite (fun C : Finset (Fin 2) => decide (1 ∈ C))).comp hC
  have hmem : ComputableInPolyTime
      (fun a => word (memoryCodeX2.code (κ a)) (netMem (C a) (q a) (st a))) i encBits :=
    (netMemW_lift hκ hc₀ hc₁ hq hst).of_enc_eq fun a =>
      congrArg encBits (netMemW_word (C a) (q a) (st a)).symm
  Compiled.ofEq F
    (Compiled.ite F (fun a => netSender (C a) (q a) = true)
      ((netSenderW_lift hc₀ hc₁ hq).of_enc_eq fun a => congrArg encBool
        ((Bool.decide_eq_true).trans (netSenderW_word (C a) (q a)).symm))
      (Compiled.senderStep F hF hκ P (fun a => netMem (C a) (q a) (st a)) hmem)
      (Compiled.ite F (fun a => netReceiver (C a) (q a) = true)
        ((netReceiverW_lift hc₀ hc₁ hq).of_enc_eq fun a => congrArg encBool
          ((Bool.decide_eq_true).trans (netReceiverW_word (C a) (q a)).symm))
        (Compiled.receiverStep F hF hκ P (fun a => netMem (C a) (q a) (st a)) hmem
          (fun a => netStart (q a))
          ((schedIs_lift hq 1).of_enc_eq fun a => congrArg encBool (netStartW_word (q a)).symm))
        (Compiled.pure F (fun a => (netOut (q a) (st a), netMem (C a) (q a) (st a)))
          ((bitsAppend (netOutW_lift hκ hq hst) hmem).of_enc_eq fun a => by
            rw [word_prod, ← netOutW_word (q a) (st a)]; rfl))))
    fun a => (network_eq (C a) (q a) (st a)).symm

end Compile

end QromOT.BatchOT.Grouped.Lattice.Certified
