import QromOT.Efficiency.Reduction.Codec.PassiveScheduleDecode
import QromOT.Efficiency.Reduction.Codec.HonestUniform

/-! Fixed offsets in the buffered passive transcript and its mailboxes. -/

noncomputable section
set_option backward.isDefEq.respectTransparency false
namespace QromOT.BatchOT.Global.CertifiedFixedCodec.PassiveSchedule

open Cslib Cslib.Crypto.Protocols.UC.Quantum
open QromOT.BatchOT QromOT.BatchOTq CertifiedNetworkCodecs CertifiedNetworkPorts CertifiedPartyUniform
open HonestQPTFrame

variable {P : Params}

def frontPrefixOff (P : Params) : ℕ := 1 + (prefixPatch P).width
def stageOff (D : Fields P) : ℕ := frontPrefixOff P + (option (prefixRecord P D)).width
def frontSenderOff (D : Fields P) : ℕ := stageOff D + 2
def frontReceiverOff (D : Fields P) : ℕ := frontSenderOff D + (realReply P D).width
def stageWord : FS.PassiveExchange.Stage → Word
  | .keys => [false,false]
  | .response => [true,false]
  | .rest => [false,true]

theorem stageWord_exact (s : FS.PassiveExchange.Stage) : word prefixStage s = stageWord s := by
  cases s <;> decide

def prefixPresent (f : Word) (P : Params) : Bool := (slice f (frontPrefixOff P) 1).headD false
def stageAt (D : Fields P) (f : Word) : Word := slice f (stageOff D) 2
def keysAt (P : Params) (f : Word) : Word := slice f (frontPrefixOff P + 1) (flight1Code P).width
def responseAt (D : Fields P) (f : Word) : Word :=
  slice f (frontPrefixOff P + 1 + (flight1Code P).width + (SimQPT.digestCode P).width + P.seedCode.width)
    (flight4 P D).width
def senderAt (D : Fields P) (f : Word) : Word := slice f (frontSenderOff D) (realReply P D).width
def receiverAt (D : Fields P) (f : Word) : Word := slice f (frontReceiverOff D) (realReply P D).width

def frontStem (D : Fields P) (v : FS.PassiveReads.Small P) : Word :=
  [true] ++ word (prefixPatch P) v.hashes ++ word (option (prefixRecord P D)) v.prefixData

theorem frontStem_length (D : Fields P) (v : FS.PassiveReads.Small P) :
    (frontStem D v).length = stageOff D := by
  simp only [frontStem,stageOff,frontPrefixOff,List.length_append,List.length_cons,List.length_nil,
    Nat.zero_add,CertifiedPartyUniform.length_word]

private def smallFieldsCode (D : Fields P) :=
  (prefixPatch P).prod ((option (prefixRecord P D)).prod
    (prefixStage.prod ((realReply P D).prod (realReply P D))))

theorem frontWord (D : Fields P) (v : FS.PassiveReads.Small P) :
    word (passiveFront P D) (some v) = frontStem D v ++ stageWord v.stage ++
      word (realReply P D) v.fromSender ++ word (realReply P D) v.fromReceiver := by
  have h : word (passiveFront P D) (some v) =
      [true] ++ word (smallFieldsCode D) (v.hashes,v.prefixData,v.stage,v.fromSender,v.fromReceiver) := by
    unfold passiveFront
    rw [senderOptionSome,word_transfer]
    rfl
  rw [h]
  simp only [smallFieldsCode,CertifiedPartyUniform.word_prod,stageWord_exact,frontStem,List.append_assoc]

theorem prefixPresent_exact (D : Fields P) (v : FS.PassiveReads.Small P) :
    prefixPresent (word (passiveFront P D) (some v)) P = v.prefixData.isSome := by
  rw [frontWord]
  have h : ([true] ++ word (prefixPatch P) v.hashes).length = frontPrefixOff P := by
    simp [frontPrefixOff,CertifiedPartyUniform.length_word]
    omega
  rw [prefixPresent,← h]
  simp only [frontStem,List.append_assoc,slice]
  cases v.prefixData <;> simp [HonestQPTFrame.word_none,HonestQPTFrame.word_some,tag]

theorem stageAt_exact (D : Fields P) (v : FS.PassiveReads.Small P) :
    stageAt D (word (passiveFront P D) (some v)) = stageWord v.stage := by
  rw [frontWord,stageAt,← frontStem_length D v]
  have h : (stageWord v.stage).length = 2 := by cases v.stage <;> rfl
  rw [← h]
  simpa only [List.append_assoc] using slice_append (frontStem D v) (stageWord v.stage)
    (word (realReply P D) v.fromSender ++ word (realReply P D) v.fromReceiver)

theorem senderAt_exact (D : Fields P) (v : FS.PassiveReads.Small P) :
    senderAt D (word (passiveFront P D) (some v)) = word (realReply P D) v.fromSender := by
  rw [frontWord,senderAt,frontSenderOff,← frontStem_length D v]
  have h : (stageWord v.stage).length = 2 := by cases v.stage <;> rfl
  simpa only [h,List.length_append,CertifiedPartyUniform.length_word] using
    slice_append (frontStem D v ++ stageWord v.stage) (word (realReply P D) v.fromSender)
      (word (realReply P D) v.fromReceiver)

theorem receiverAt_exact (D : Fields P) (v : FS.PassiveReads.Small P) :
    receiverAt D (word (passiveFront P D) (some v)) = word (realReply P D) v.fromReceiver := by
  rw [frontWord,receiverAt,frontReceiverOff,frontSenderOff,← frontStem_length D v]
  have h : (stageWord v.stage).length = 2 := by cases v.stage <;> rfl
  simpa only [h,List.length_append,List.append_nil,CertifiedPartyUniform.length_word] using
    slice_append (frontStem D v ++ stageWord v.stage ++ word (realReply P D) v.fromSender)
      (word (realReply P D) v.fromReceiver) []

theorem stemAt_exact (D : Fields P) (v : FS.PassiveReads.Small P) :
    (word (passiveFront P D) (some v)).take (stageOff D) = frontStem D v := by
  rw [frontWord,← frontStem_length D v]
  simp only [List.append_assoc,List.take_left]

end QromOT.BatchOT.Global.CertifiedFixedCodec.PassiveSchedule
