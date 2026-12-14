import EchoOT.BatchOT.Global.M6SimQPTSenderDecisionPairs
import EchoOT.BatchOT.Global.M6SimQPTSenderDecisionReadBatch

namespace EchoOT.BatchOT.Global.M6SimQPTExplicit

open Cslib Cslib.Quantum Cslib.Probability Cslib.Crypto.Protocols.UC.Quantum
open EchoOT.BatchOT EchoOT.BatchOTq EchoOT.BatchOTq.Sender Compact CorruptSender
open M6NetworkCodecs M6NetworkPorts M6HonestQPTState M6HonestQPTField
open M6HonestQPTAddrWord M6HonestQPTReadWord M6HonestQPTRecord M6HonestQPTSparse
open M6HonestQPTFirst (LocalWidths)
open M6HonestQPTFrame (FieldWidths)
open Turing.MultiTapeTM ComputableInPolyTime

variable {Sid : Type} [Session Sid] {F : ℕ → Params} {D : ∀ k, Fields (F k)}
  {T : ∀ k, TapeFields (F k)} {Ch : Type}

theorem extractAddrs_lift (sid : Sid) (R : ReadFields F sid) (A : Algebra F D)
    (w : FieldWidths F D T) (wa : LocalWidths F)
    {X : Type} {enc : X ↪ Word} {k : X → ℕ} {d y u ζ : X → Word}
    (hk : ComputableInPolyTime k enc encUnary) (hd : ComputableInPolyTime d enc encBits)
    (hy : ComputableInPolyTime y enc encBits) (hu : ComputableInPolyTime u enc encBits)
    (hz : ComputableInPolyTime ζ enc encBits) :
    ComputableInPolyTime (fun x => extractAddrs sid A (k x) (d x) (y x) (u x) (ζ x)) enc
      (encList encBits) := by
  let p := fst enc encUnary
  let j := snd enc encUnary
  have l0 := extractAddr_lift A w wa (hk.comp p) j (const [false]) (hd.comp p) (hy.comp p) (hu.comp p) (hz.comp p)
  have l1 := extractAddr_lift A w wa (hk.comp p) j (const [true]) (hd.comp p) (hy.comp p) (hu.comp p) (hz.comp p)
  have step := (cons encBits).comp (l0.prod ((cons encBits).comp (l1.prod (const []))))
  exact physicalBatch_lift sid (R.addressWidth.comp hk)
    ((flatten encBits).comp (mapWithInput (ComputableInPolyTime.range.comp (w.n.comp hk)) step))

theorem extractPairWords_lift (sid : Sid) (R : ReadFields F sid) (A : Algebra F D) (B : Crypto F D T)
    (w : FieldWidths F D T) (wa : LocalWidths F)
    {X : Type} {enc : X ↪ Word} {k : X → ℕ} {d y u ζ Y : X → Word} {hist : X → List Word}
    (hk : ComputableInPolyTime k enc encUnary) (hd : ComputableInPolyTime d enc encBits)
    (hy : ComputableInPolyTime y enc encBits) (hu : ComputableInPolyTime u enc encBits)
    (hz : ComputableInPolyTime ζ enc encBits) (hY : ComputableInPolyTime Y enc encBits)
    (hh : ComputableInPolyTime hist enc (encList encBits)) :
    ComputableInPolyTime
      (fun x => extractPairWords sid R A B (k x) (d x) (y x) (u x) (ζ x) (Y x) (hist x)) enc encBits := by
  let p := fst enc encUnary
  let j := snd enc encUnary
  have e0 := extractMessage_lift sid R A B w wa (hk.comp p) j (const [false])
    (hd.comp p) (hy.comp p) (hu.comp p) (hz.comp p) (hY.comp p) (hh.comp p)
  have e1 := extractMessage_lift sid R A B w wa (hk.comp p) j (const [true])
    (hd.comp p) (hy.comp p) (hu.comp p) (hz.comp p) (hY.comp p) (hh.comp p)
  exact bitsFlatten (mapWithInput (ComputableInPolyTime.range.comp (w.n.comp hk)) (bitsAppend e0 e1))

noncomputable def senderPayloadWord (sid : Sid) (R : ReadFields F sid) (A : Algebra F D) (B : Crypto F D T)
    (fetch : ℕ → Word → FunctionOracleComp (DeviceOperation ⊕ Ch) Word)
    (k : ℕ) (d y u ζ Y : Word) : FunctionOracleComp (DeviceOperation ⊕ Ch) Word :=
  extractPairWords sid R A B k d y u ζ Y <$>
    senderReadBatch sid R fetch k (extractAddrs sid A k d y u ζ) []

theorem senderPayloadWord_lift [DecidableEq Ch]
    (sid : Sid) (R : ReadFields F sid) (A : Algebra F D) (B : Crypto F D T)
    (w : FieldWidths F D T) (wa : LocalWidths F)
    (fetch : ℕ → Word → FunctionOracleComp (DeviceOperation ⊕ Ch) Word)
    (hf : IsOraclePPTOn (encProd encUnary encBits) encBits (fun p : ℕ × Word => fetch p.1 p.2))
    {X : Type} {enc : X ↪ Word} {k : X → ℕ} {d y u ζ Y : X → Word}
    (hk : ComputableInPolyTime k enc encUnary) (hd : ComputableInPolyTime d enc encBits)
    (hy : ComputableInPolyTime y enc encBits) (hu : ComputableInPolyTime u enc encBits)
    (hz : ComputableInPolyTime ζ enc encBits) (hY : ComputableInPolyTime Y enc encBits) :
    IsOraclePPTOn enc encBits (fun x => senderPayloadWord sid R A B fetch (k x) (d x) (y x) (u x) (ζ x) (Y x)) := by
  let p := fst enc (encList encBits)
  exact (senderReadBatch_ppt sid R fetch hf hk (extractAddrs_lift sid R A w wa hk hd hy hu hz) (const [])).map_with
    (extractPairWords_lift sid R A B w wa (hk.comp p) (hd.comp p) (hy.comp p) (hu.comp p)
      (hz.comp p) (hY.comp p) (snd enc (encList encBits)))

theorem senderPayloadWord_exact (sid : Sid) (R : ReadFields F sid) (A : Algebra F D) (B : Crypto F D T)
    (fetch : ℕ → Word → FunctionOracleComp (DeviceOperation ⊕ Ch) Word)
    (k : ℕ) (fin : SimFin (F k)) (Y : (F k).Flight6)
    (read : (x : (F k).Addr) → FunctionOracleComp (DeviceOperation ⊕ Ch) (BitString (F k).w))
    (hfetch : ∀ x, fetch k (keyWord sid x) = List.ofFn <$> read x) :
    senderPayloadWord sid R A B fetch k (word (F k).labCode fin.D)
      (word ((F k).labCode.pi (F k).n) fin.ystar) (word (choice (F k)) fin.u)
      (word (F k).outSaltCode Y.1) (word (pairs (F k) (D k)) Y.2) =
    (fun hist => word (pairs (F k) (D k)) (simPairs ((table (R.fallback k) hist).out Y.1) fin.D fin.ystar fin.u Y.2)) <$>
      M6SimQPT.readTape
        (fun x => (fun raw => (Function.partialInv (mainEnc (F k) x) raw).getD (R.fallback k x)) <$> read x)
        (readOrder (Finset.univ.image (SimSender.outAddress Y.1 fin))) [] := by
  rw [senderPayloadWord,extractAddrs_exact,← List.map_nil (f := entry sid),
    senderReadBatch_exact sid R fetch k _ [] read hfetch,Functor.map_map]
  congr 1
  funext t
  exact extractPairWords_exact sid R A B k fin Y t

end EchoOT.BatchOT.Global.M6SimQPTExplicit
