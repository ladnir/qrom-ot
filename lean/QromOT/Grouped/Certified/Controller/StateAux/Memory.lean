import QromOT.Grouped.Certified.Controller.StateAux.Stage
import QromOT.Grouped.Certified.Honest.StateAux.Memory
import QromOT.Grouped.Certified.Sample.Codes

/-! # X3s1: word codes of the simulator tape, the simulator memory and the mailbox

* `Sim.Tape (shape k)`: X2a's `Sample.tapeCode` (nine full fixed-width blocks in structure order
  `r, s, keys, k, z, h, tags, pads, correction`); validation by a length test
  (`valid_tape`). Its default `tapeDefault` is the value the code decodes the all-zero word to
  (`fullDefault`: an explicit `Option.get` of the code's own decoder, no choice).
* `Sim.Memory (shape k)`: `simMemoryCode` lays out `tape`, `stage`, `fromSender`,
  `fromReceiver` side by side (`simMemory_word`); the mailboxes use the honest memory's
  `State.memMail = Wire.realReply` (presence bit, message code). Default: the default tape,
  stage `start`, empty mailboxes (`simMemoryDefault`).
* `Encoding.Mail (shape k)`: `mailCode` is the two mailboxes side by side; default `(none, none)`.

Every code has a fixed width (`*_length`) computable in unary polynomial time and a
polynomial-time membership test (`HasValidation`); a non-codeword decodes to `none`
(`BitCode.dec`, `readWord` falls back to the default).
-/
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1600000
set_option synthInstance.maxSize 4096
namespace QromOT.BatchOT.Grouped.Lattice.FourWay.SimState
open Cslib Cslib.Crypto.Protocols.UC Cslib.Crypto.Protocols.UC.Quantum
open Turing.MultiTapeTM ComputableInPolyTime
open QromOT.BatchOTq QromOT.BatchOT.Grouped.Shape
open FS.Growing
open QromOT.BatchOT.Global
open CertifiedNetworkCodecs CertifiedNetworkPorts CertifiedPartyUniform CertifiedFixedCodec
open Wire (Full valid_of_full)
open State (memMail uniform_memMail)

/-! ## Defaults of full codes -/

theorem full_dec_isSome {X : Type} {c : BitCode X} (h : Full c) (b : Fin c.width → Bool) :
    (c.dec b).isSome := by
  obtain ⟨x, hx⟩ := h b
  rw [← hx, c.dec_enc]
  rfl

/-- The value a full code decodes the all-zero word to. -/
def zeroOf {X : Type} (c : BitCode X) (h : Full c) : X :=
  (c.dec fun _ => false).get (full_dec_isSome h _)

theorem word_zeroOf {X : Type} (c : BitCode X) (h : Full c) :
    word c (zeroOf c h) = List.replicate c.width false := by
  have he : c.enc (zeroOf c h) = fun _ => false :=
    c.enc_dec _ _ (Option.some_get (full_dec_isSome h _)).symm
  change List.ofFn (c.enc (zeroOf c h)) = _
  rw [he, List.ofFn_const]

/-- The all-zero default of a uniformly wide full code. -/
def fullDefault {X : ℕ → Type} {c : ∀ k, BitCode (X k)} (w : HasWidth c) (h : ∀ k, Full (c k)) :
    DefaultWord c :=
  ⟨fun k => zeroOf (c k) (h k), (Wire.zeros_ppt w).of_enc_eq
    fun k => congrArg encBits (word_zeroOf (c k) (h k))⟩

/-! ## The simulator tape -/

/-- **The simulator tape code** (X2a). -/
abbrev tape (k : ℕ) : BitCode (Sim.Tape (shape k)) := Sample.tapeCode k

theorem width_tape : HasWidth tape := Sample.tape_width
theorem valid_tape : HasValidation tape := valid_of_full Sample.tape_width Sample.tape_full
theorem uniform_tape : UniformCode tape := ⟨width_tape, valid_tape⟩

/-- The tape the all-zero word codes. -/
def tapeDefault : DefaultWord tape := fullDefault (c := tape) width_tape fun k => Sample.tape_full k

theorem tapeDefault_word (k : ℕ) :
    word (tape k) (tapeDefault.val k) = List.replicate (tape k).width false :=
  word_zeroOf (tape k) (Sample.tape_full k)

/-- The tape word: the nine fields side by side (X2a's codes). -/
theorem tape_word (k : ℕ) (t : Sim.Tape (shape k)) :
    word (tape k) t =
      word (Sample.recvCode k) t.r ++ word (Sample.sendCode k) t.s ++
        word (Sample.branchGrid k (bitsCode (kcSize k))) t.keys ++ word (Wire.first k) t.k ++
        word (Sample.maskCode k) t.z ++ word (bvCode (digestSize k)) t.h ++
        word (bitsCode (count k)) t.tags ++ word (gridCode (n k) (n k)) t.pads ++
        word (bitsCode (n k)) t.correction := by
  rw [tape, Sample.tapeCode, Wire.word_transfer, Sample.tapeTuple]
  repeat erw [CertifiedPartyUniform.word_prod]
  simp only [List.append_assoc]
  rfl

/-! ## The simulator memory -/

/-- The simulator memory as a tuple. -/
abbrev SimTuple (k : ℕ) :=
  Sim.Tape (shape k) × Sim.Stage (shape k) × Option (shape k).Message × Option (shape k).Message

def simEquiv (k : ℕ) : Sim.Memory (shape k) ≃ SimTuple k where
  toFun m := (m.tape, m.stage, m.fromSender, m.fromReceiver)
  invFun m := ⟨m.1, m.2.1, m.2.2.1, m.2.2.2⟩
  left_inv _ := rfl
  right_inv _ := rfl

/-- The four fields side by side. -/
def simTuple (k : ℕ) : BitCode (SimTuple k) :=
  (tape k).prod ((stage k).prod ((memMail k).prod (memMail k)))

/-- **The simulator memory code.** -/
def simMemoryCode (k : ℕ) : BitCode (Sim.Memory (shape k)) :=
  (simTuple k).transfer (simEquiv k)

theorem uniform_simTuple : UniformCode simTuple :=
  uniform_tape.prod (uniform_stage.prod (uniform_memMail.prod uniform_memMail))

theorem uniform_simMemoryCode : UniformCode simMemoryCode := uniform_simTuple.transfer simEquiv

theorem width_simMemoryCode : HasWidth simMemoryCode := uniform_simMemoryCode.width
theorem valid_simMemoryCode : HasValidation simMemoryCode := uniform_simMemoryCode.valid

/-- The memory word is the four field words side by side. -/
theorem simMemory_word (k : ℕ) (m : Sim.Memory (shape k)) :
    word (simMemoryCode k) m =
      word (tape k) m.tape ++ word (stage k) m.stage ++ word (memMail k) m.fromSender ++
        word (memMail k) m.fromReceiver := by
  rw [simMemoryCode, Wire.word_transfer, simTuple]
  simp only [CertifiedPartyUniform.word_prod, List.append_assoc]
  rfl

/-- Every memory word has the fixed width of the code (growth `0`). -/
theorem simMemory_length (k : ℕ) (m : Sim.Memory (shape k)) :
    (word (simMemoryCode k) m).length = (simMemoryCode k).width := length_word _ _

theorem simMemoryCode_width (k : ℕ) : (simMemoryCode k).width =
    (tape k).width + ((stage k).width + ((memMail k).width + (memMail k).width)) := rfl

/-- The default tape, stage `start` and empty mailboxes. -/
def simMemoryDefault : DefaultWord simMemoryCode :=
  (tapeDefault.prod (stageDefault.prod ((DefaultWord.none Wire.width_message).prod
    (DefaultWord.none Wire.width_message)))).transfer simEquiv

theorem simMemoryDefault_val (k : ℕ) :
    simMemoryDefault.val k = { tape := tapeDefault.val k } := rfl

/-! ## The mailbox of the full-corruption controller -/

/-- **The mailbox code**: `fromSender`, then `fromReceiver`. -/
def mailCode (k : ℕ) : BitCode (Encoding.Mail (shape k)) := (memMail k).prod (memMail k)

theorem uniform_mailCode : UniformCode mailCode := uniform_memMail.prod uniform_memMail

theorem width_mailCode : HasWidth mailCode := uniform_mailCode.width
theorem valid_mailCode : HasValidation mailCode := uniform_mailCode.valid

theorem mail_word (k : ℕ) (s : Encoding.Mail (shape k)) :
    word (mailCode k) s = word (memMail k) s.1 ++ word (memMail k) s.2 :=
  CertifiedPartyUniform.word_prod _ _ _

theorem mail_length (k : ℕ) (s : Encoding.Mail (shape k)) :
    (word (mailCode k) s).length = (mailCode k).width := length_word _ _

/-- The empty mailbox `(none, none)` (the controller's `init`). -/
def mailDefault : DefaultWord mailCode :=
  (DefaultWord.none Wire.width_message).prod (DefaultWord.none Wire.width_message)

theorem mailDefault_val (k : ℕ) : mailDefault.val k = (none, none) := rfl

end QromOT.BatchOT.Grouped.Lattice.FourWay.SimState
