import QromOT.Grouped.Certified.Honest.HandleAux.Call

/-! # X2h: the two branches of the honest handler on words

* `NetCompiled F`: the type of the compiled network activation over the handler calls (X1n
  `Compiled.network` at the fetcher `F.comap callEnc netIndex netIndex_ppt`, the corruption set
  `x.1.corrupted`, the schedule `netSched` and the memory `netMem`); an argument.
* `netBranch N`: its output word split into `(reply word, memory word)`; `netBranch_ppt`.
* `party_exact`: on the party channel the lowered handler is `partyBranch`.
* `net_exact`: on the network channel the lowered handler is `netBranch N`, for every fetcher
  with `typed = honestTyped sid` (`honest_lower`).
-/
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1600000
set_option synthInstance.maxSize 4096
namespace QromOT.BatchOT.Grouped.Lattice.FourWay.HonestHandle
open Cslib Cslib.Quantum Cslib.Probability Cslib.Crypto.Protocols.UC Cslib.Crypto.Protocols.UC.Quantum
open Cslib.Crypto.Protocols.UC.Quantum.Computational
open Turing.MultiTapeTM ComputableInPolyTime DepWordInterface
open QromOT.BatchOTq QromOT.BatchOT.Grouped.Shape QromOT.BatchOT.Grouped.Shape.Encoding
open QromOT.BatchOT.Global
open CertifiedNetworkCodecs CertifiedNetworkPorts CertifiedPartyUniform
open QromOT.BatchOT.Global.SimQPT (WordStage)
open QromOT.BatchOT.Grouped.Lattice.Certified (memoryCodeX2 Fetcher Compiled honestCodec realL
  realL_party)

variable {Sid : Type} [Global.Session Sid] [DecidableEq Sid] (sid : Sid)

/-- **The X1n argument**: the compiled network activation over the handler calls. -/
abbrev NetCompiled (F : HonestFetcher Sid) :=
  Compiled (F.comap callEnc netIndex netIndex_ppt)
    (fun x : Call => (Wire.realReply x.1.secParam).prod (memoryCodeX2.code x.1.secParam))
    (fun x => network x.1.corrupted (netSched x) (netMem x))

/-- Split a network output word at the reply width. -/
def splitReply (x : Call × List Bool) : List Bool × List Bool :=
  (x.2.take (Wire.realReply x.1.1.secParam).width, x.2.drop (Wire.realReply x.1.1.secParam).width)

theorem splitReply_ppt :
    ComputableInPolyTime splitReply (encProd callEnc encBits) (encProd encBits encBits) := by
  have hw : ComputableInPolyTime (fun x : Call × List Bool => (Wire.realReply x.1.1.secParam).width)
      (encProd callEnc encBits) encUnary :=
    Wire.width_realReply.comp (call_k.comp (fst _ _))
  exact (bitsTakeWithInput (snd _ _) hw).prod (bitsDropWithInput (snd _ _) hw)

theorem splitReply_word (x : Call)
    (r : Option (shape x.1.secParam).Message × (shape x.1.secParam).Memory) :
    splitReply (x, word ((Wire.realReply x.1.secParam).prod (memoryCodeX2.code x.1.secParam)) r) =
      (word (Wire.realReply x.1.secParam) r.1, word (memoryCodeX2.code x.1.secParam) r.2) := by
  rw [word_prod]
  simp only [splitReply, ← length_word (Wire.realReply x.1.secParam) r.1, List.take_left',
    List.drop_left']

/-- The network branch: the compiled activation, output split into reply and memory words. -/
def netBranch {F : HonestFetcher Sid} (N : NetCompiled F) (x : Call) :
    FunctionOracleComp (DeviceOperation ⊕ (setupPort (Sid := Sid)).words.Channel)
      (List Bool × List Bool) :=
  (fun w => splitReply (x, w)) <$> N.run x

theorem netBranch_ppt {F : HonestFetcher Sid} (N : NetCompiled F) :
    IsOraclePPTOn callEnc (encProd encBits encBits) (netBranch N) :=
  N.ppt.map_with (f := fun x w => splitReply (x, w)) splitReply_ppt

/-! ## The lowered handler on the two channels -/

variable {AQ AR : ℕ → Type} {LA : (k : ℕ) → ℕ → AQ k → Type}
  (external : Presentation (fun k => LA k k) (fun k => netSpec (AQ k) (AR k)))

/-- The lowered word activation of the honest certificate (the `handle` field's program). -/
abbrev handleWord (x : Call) :
    FunctionOracleComp (DeviceOperation ⊕ (setupPort (Sid := Sid)).words.Channel)
      (List Bool × List Bool) :=
  qWordHandleDep (fun k C => Quantum.GlobalPort.bindTarget
      ((realL encoding sid setupPort (LA := LA) external partyPort).protocol k) k C)
    (setupPort (Sid := Sid)).words (partyPort.words.sum rawReal.words)
    (setupPort (Sid := Sid)).lend (DepWordInterface.lendSum partyPort.lend rawReal.lend)
    (fun _ => Fin.valEmbedding) (honestCodec encoding sid setupPort (LA := LA) external partyPort)
    x.1 x.2.1 x.2.2

omit [DecidableEq Sid] in
/-- **Party channel**: the lowered handler is the X2p word step on normalized words. -/
theorem party_exact (c : partyPort.words.Channel) (p : PPTParam 2) (w s : List Bool) :
    handleWord sid external (p, ((.inl c, w), s)) = partyBranch c (p, ((.inl c, w), s)) := by
  let q := partyPort.words.decodeQuery p.secParam c w
  let st := netMem (p, ((.inl c, w), s))
  have h := HonestParty.wordStep_exact p.secParam p.corrupted q.1 q.2 st
  calc handleWord sid external (p, ((.inl c, w), s))
      = pure (word (partyReply (batch p.secParam) (Wire.fields p.secParam))
          (Shape.party p.corrupted q.1 q.2 st).1,
        word (memoryCodeX2.code p.secParam) (Shape.party p.corrupted q.1 q.2 st).2) := rfl
    _ = pure (HonestParty.wordStep (p.secParam, p.corrupted,
          word (partyRequest (batch p.secParam) (Wire.fields p.secParam)) (q.1, q.2),
          word (memoryCodeX2.code p.secParam) st)) := by rw [h]
    _ = partyBranch c (p, ((.inl c, w), s)) := rfl

/-- **Network channel**: for every fetcher whose typed reads are `honestTyped sid`, the lowered
handler is the compiled network activation, split into reply and memory words. -/
theorem net_exact (F : HonestFetcher Sid) (hF : F.typed = honestTyped sid) (N : NetCompiled F)
    (c : rawReal.words.Channel) (p : PPTParam 2) (w s : List Bool) :
    handleWord sid external (p, ((.inr c, w), s)) = netBranch N (p, ((.inr c, w), s)) := by
  cases c
  let x : Call := (p, ((.inr (), w), s))
  calc handleWord sid external x
      = (fun r : Option (shape p.secParam).Message × (shape p.secParam).Memory =>
          (word (Wire.realReply p.secParam) r.1, word (memoryCodeX2.code p.secParam) r.2)) <$>
        qLowerWith ((setupPort (Sid := Sid)).words.atParam p.secParam)
          ((setupPort (Sid := Sid)).lend p.secParam)
          (WirePos.frame (Fin.valEmbedding : (encoding (Sid := Sid) p.secParam).Scratch ↪ ℕ) 0
            (Equiv.equivOfIsEmpty Empty (Fin 0))) p.replyBound
          (((Quantum.GlobalPort.bindTarget
            ((realL encoding sid setupPort (LA := LA) external partyPort).protocol p.secParam)
            p.secParam p.corrupted).handle (.inr (netSched x))).run (netMem x)) := rfl
    _ = (fun r : Option (shape p.secParam).Message × (shape p.secParam).Memory =>
          (word (Wire.realReply p.secParam) r.1, word (memoryCodeX2.code p.secParam) r.2)) <$>
        F.interp (p, active (netSched x)) (network p.corrupted (netSched x) (netMem x)) := by
      rw [honest_lower sid external F hF]
    _ = netBranch N x := by
      rw [netBranch, N.exact x, Functor.map_map]
      exact congrArg (· <$> _) (funext fun r => (splitReply_word x r).symm)

end QromOT.BatchOT.Grouped.Lattice.FourWay.HonestHandle
