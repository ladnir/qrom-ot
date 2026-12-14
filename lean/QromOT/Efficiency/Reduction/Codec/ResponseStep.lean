import QromOT.Efficiency.Reduction.Codec.ResponseSlots
import QromOT.Efficiency.Reduction.Codec.ResponseResult
import QromOT.Efficiency.Reduction.Codec.Correction

namespace QromOT.BatchOT.Global.CertifiedFixedCodec

open Cslib Cslib.Crypto.Protocols.UC Cslib.Crypto.Protocols.UC.Quantum
open QromOT.BatchOT QromOT.BatchOTq AuthenticatedLayout CertifiedNetworkCodecs CertifiedNetworkPorts CertifiedPartyUniform
open HonestQPTState (TapeFields recvCoins rows)
open HonestQPTFrame (slice recvTapeWord_exact recvTapeWord)
open HonestQPTTags HonestQPTField

variable {Sid : Type} [Session Sid] {F : ℕ → Params}
  {T : ∀ k, TapeFields (F k)} {D : ∀ k, Fields (F k)}

def senderResponseStep {X : Type} (sid : Sid) (eval : X → Word → Word) (x : X)
    (A : Algebra F D) (B : Crypto F D T) (I : CheckIndex F D) (k : ℕ) (st : Word) : Word × Word :=
  let P := F k
  let aw := GlobalLayout.addressBits P Sid
  let p := senderResponsePacket (T k) (D k) st
  if formatOK B k p then
    let h := fixedRead sid .bind eval x aw P.wb p
    let ρ := fixedRead sid .challenge eval x aw P.seedCode.width (senderDigest (T k) (D k) st ++ h)
    let setup := fixedMain sid eval x P .setupShared []
    let tweak := fixedMain sid eval x P .tweakExp ρ
    let exp := fixedMain sid eval x P .checkExp ρ
    let tape := senderTapeAt (T k) (D k) st
    let b := tape.take (rows P zmod2Code).width
    let keys := slice tape (rows P zmod2Code).width (rows P (T k).keygen).width
    let offsets := slice p P.saltCode.width (2 * P.offsetCode.width)
    let cts := p.drop (P.saltCode.width + 2 * P.offsetCode.width)
    let lab := packedLabels A B k setup tweak keys cts b offsets
    let salt := packetSalt P p
    let tags := senderResponseTags (T k) (D k) st
    let ok := fixedTagsOK sid eval x A B I k salt ρ exp lab tags
    let α := senderOutSeed (T k) (D k) st
    let σ := (senderChoiceAt (T k) (D k) st).drop 1
    senderResponseResult (T k) (D k) st lab α (correctionWord A B k α σ lab) ok
  else senderResponseResult (T k) (D k) st [] [] [] false

theorem senderResponseStep_exact {X : Type} (sid : Sid) (eval : X → Word → Word)
    (x : X) (A : Algebra F D) (B : Crypto F D T) (I : CheckIndex F D) (k : ℕ)
    (tab : Sid → FixedTables.Tables (F k))
    (exactEval : ∀ a : Key (F k), eval x (List.ofFn (encodeAddress sid a)) =
      List.ofFn (encodeAnswer (Sid := Sid) a (readTables tab (sid,a))))
    (d : FS.KeyMemory.Coins (F k)) (m : FS.KeyMemory.Memory (F k))
    (dig : BitVec (F k).wb) (f : (F k).Flight4) (σ : (F k).Choice)
    (hp : m.phase = .checking dig) (hf : m.fromSender = some (.response f)) (hc : m.choice = some σ) :
    senderResponseStep sid eval x A B I k (word (senderPrefix (F k) (T k) (D k)) (d,m)) =
      let v := tab sid
      let h := v.bind f.1
      let r := FS.KeyMemory.checked m (receiverOn v.main v.bind
        (FS.KeyMemory.atResponse m (v.challenge (dig,h)) h) (.f4 f))
      (word (realReply (F k) (D k)) r.1,word (senderPrefix (F k) (T k) (D k)) (d,r.2)) := by
  let P := F k
  let bank := (tab sid).main
  let ρ := (tab sid).challenge (dig,(tab sid).bind f.1)
  let lab := Receiver.labels bank m.coins ρ f.1
  let u : P.Flight5 := (m.coins.ab, fun j => σ j + P.π (mix (P.outRow m.coins.ab j) lab))
  simp only [senderResponseStep,senderResponsePacket_exact _ _ _ _ _ hf,formatOK_exact,
    senderDigest_exact _ _ _ _ _ hp,fixedBind_exact sid eval x tab exactEval,fixedChallenge_exact sid eval x tab exactEval,
    senderTapeAt_exact,senderResponseTags_exact _ _ _ _ _ hf,senderOutSeed_exact,senderChoiceAt_exact,hc,
    senderOptionSome,List.drop_succ_cons,List.drop_zero]
  have hB : (word (recvCoins P (T k) (D k)) m.coins).take (rows P zmod2Code).width =
      word (rows P zmod2Code) m.coins.b := by
    rw [recvTapeWord_exact,recvTapeWord]
    simp only [List.append_assoc]
    rw [← word_length (rows P zmod2Code) m.coins.b,List.take_append_of_le_length le_rfl,List.take_length]
  have hK : slice (word (recvCoins P (T k) (D k)) m.coins) (rows P zmod2Code).width
      (rows P (T k).keygen).width = word (rows P (T k).keygen) m.coins.key := by
    rw [recvTapeWord_exact,recvTapeWord]
    simpa only [List.append_assoc,word_length] using HonestQPTFrame.slice_append
      (word (rows P zmod2Code) m.coins.b) (word (rows P (T k).keygen) m.coins.key)
      (word (rows P P.padCode) m.coins.z ++ word (rows P P.padCode) m.coins.d ++
        word P.seedCode m.coins.ρ ++ word (D k).outSeed m.coins.ab)
  have hP : word (packetCode P) f.1 = word P.saltCode f.1.1 ++ word P.offsetCode f.1.2.1 ++
      word P.offsetCode f.1.2.2.1 ++ word (rows P P.rowCtCode) f.1.2.2.2 := by
    simp only [packetCode,CertifiedPartyUniform.word_prod,List.append_assoc]
    rfl
  have hO : slice (word (packetCode P) f.1) P.saltCode.width (2 * P.offsetCode.width) =
      word P.offsetCode f.1.2.1 ++ word P.offsetCode f.1.2.2.1 := by
    rw [hP]
    simpa only [List.append_assoc,List.length_append,word_length,Nat.two_mul] using HonestQPTFrame.slice_append
      (word P.saltCode f.1.1) (word P.offsetCode f.1.2.1 ++ word P.offsetCode f.1.2.2.1)
      (word (rows P P.rowCtCode) f.1.2.2.2)
  have hCt : (word (packetCode P) f.1).drop (P.saltCode.width + 2 * P.offsetCode.width) =
      word (rows P P.rowCtCode) f.1.2.2.2 := by
    rw [hP,← show (word P.saltCode f.1.1 ++ word P.offsetCode f.1.2.1 ++
      word P.offsetCode f.1.2.2.1).length = P.saltCode.width + 2 * P.offsetCode.width by
        simp only [List.length_append,word_length,Nat.two_mul,Nat.add_assoc]]
    exact List.drop_left
  have hMain (j : Dom) (v : P.In j) := fixedMain_exact sid eval x tab exactEval j v
  have hs0 : fixedMain sid eval x P .setupShared [] = mainWord P .setupShared bank.shared :=
    hMain .setupShared ()
  have hs1 : word P.seedCode ρ = word (inCode P .tweakExp) ρ := rfl
  have hs2 : word P.seedCode ρ = word (inCode P .checkExp) ρ := rfl
  have ha : senderResponseResult (T k) (D k) (word (senderPrefix P (T k) (D k)) (d,m))
      [] [] [] false =
      (word (realReply P (D k)) none,word (senderPrefix P (T k) (D k))
        (d,{m with phase := .done .aborted})) := by
    simp only [senderResponseResult,Bool.false_eq_true,ite_false,abortWord_exact,
      realReply,word_option_none]
    erw [senderPutPhase_exact (T k) (D k) d m (.done .aborted)]
  rw [hB,hK,hO,hCt,hs0]
  rw [show fixedMain sid eval x P .tweakExp (word P.seedCode ρ) =
      mainWord P .tweakExp (bank ⟨.tweakExp,ρ⟩) from by rw [hs1,hMain .tweakExp ρ],
    show fixedMain sid eval x P .checkExp (word P.seedCode ρ) =
      mainWord P .checkExp (bank ⟨.checkExp,ρ⟩) from by rw [hs2,hMain .checkExp ρ]]
  erw [packedLabels_exact A B k bank m.coins ρ f.1,packetSalt_exact,
    fixedTagsOK_exact sid eval x A B I k tab exactEval m.coins ρ f,
    correctionWord_exact A B k m.coins σ lab]
  have he := senderResponseResult_exact (T k) (D k) d m lab u (Receiver.checksPass bank m.coins ρ f)
  rw [he,ha]
  by_cases hfmt : ∀ i : (F k).Row, (F k).formatValid (f.1.2.2.2 i) = true
  · have ht' : Receiver.checksPass bank {m.coins with ρ := ρ} ρ f =
        Receiver.checksPass bank m.coins ρ f := rfl
    simp only [FS.KeyMemory.atResponse,receiverOn,hc,Receiver.onFlight4,Receiver.accepts,
      hfmt,decide_true,Bool.true_and,decide_eq_true_eq]
    rw [show Receiver.checksPass (tab sid).main
      {m.coins with ρ := (tab sid).challenge (dig,(tab sid).bind f.1)}
      ((tab sid).challenge (dig,(tab sid).bind f.1)) f = Receiver.checksPass bank m.coins ρ f from ht']
    cases ht : Receiver.checksPass bank m.coins ρ f <;>
      simp [FS.KeyMemory.checked,Receiver.flight5,FS.KeyMemory.setOut,hc,u]
    exact ⟨rfl,rfl,rfl⟩
  · simp [hfmt,FS.KeyMemory.checked,FS.KeyMemory.atResponse,receiverOn,hc,Receiver.onFlight4,
      Receiver.accepts,P]

end QromOT.BatchOT.Global.CertifiedFixedCodec
