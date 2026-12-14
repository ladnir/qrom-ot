import EchoOT.BatchOT.Global.M6HonestQPTRequests
import EchoOT.BatchOT.Global.M6FixedCodecSenderSchedule

noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2500000
namespace EchoOT.BatchOT.Global.M6Profile
open Cslib Cslib.Quantum Cslib.Crypto Cslib.Crypto.Protocols.UC Cslib.Crypto.Protocols.UC.Quantum
open Cslib.Crypto.Protocols.UC.Quantum.Computational
open EchoOT.BatchOTq AuthenticatedLayout AuthReceiverReplay M6NetworkPorts M6NetworkBounds
open EchoOT.BatchOT.M6Hash Cslib.Probability FullParallel
open M6Sender (KeyReplyPort)
open Turing.MultiTapeTM ComputableInPolyTime
open M6Fixed FS M6Gate M6Rows M6Prefix M6SetupWords M6FixedCodec M6HonestQPTFrame M6PartyUniform
open M6NetworkCodecs (realReply Fields partyReply partyReply_width)
open Cslib.Encoding (undelimit dropDelimited)

variable {Sid : Type} [Session Sid] [DecidableEq Sid] {F : ℕ → Params}
  [∀ k, Nonempty (F k).Seed] [∀ k, Nonempty (F k).OutSeed]
variable (I : Instances F) (D : ∀ k, Fields (F k))
    (T : ∀ k, M6HonestQPTState.TapeFields (F k)) (sid : Sid)
    (d : ∀ k, KeyMemory.Coins (F k) × KeyMemory.Memory (F k))
variable {coords : ∀ k, Codecs (F k)} {s : ℕ} {sidCode : Sid ↪ BitString s}

omit [∀ k, Nonempty (F k).Seed] [∀ k, Nonempty (F k).OutSeed] in
theorem senderSchedule_ppt (u : PublicWords sidCode coords sid)
    (w : FieldWidths F D T) (v : FieldValidity F D T)
    (hd : ComputableInPolyTime (fun k => word (senderCode D T k) (d k)) encUnary encBits)
    (tick : ℕ → Word → Bool → Word → Word × Word)
    (htick : ComputableInPolyTime (fun p : ℕ × Word × Bool × Word =>
      tick p.1 p.2.1 p.2.2.1 p.2.2.2)
      (encProd encUnary (encProd encBits (encProd encBool encBits))) (encProd encBits encBits))
    {X : Type} {enc : X ↪ Word} {k : X → ℕ} {st msg : X → Word}
    (hk : ComputableInPolyTime k enc encUnary) (hs : ComputableInPolyTime st enc encBits)
    (hm : ComputableInPolyTime msg enc encBits) :
    ComputableInPolyTime (fun x => senderRoutedSchedule (Sid := Sid) D T d tick (k x) (st x) (msg x))
      enc (encProd encBits encBits) := by
  have hy := (normalize_ppt (senderCode D T) d (uniform_senderPrefix w v).valid hd).comp
    (g := fun x => (k x,undelimit (payload (st x))))
    (hk.prod (ComputableInPolyTime.undelimit.comp (payload_ppt.comp hs)))
  have hm' := (schedule_normalize w v).comp (hk.prod (bitsDropWithInput hm (const 1)))
  let p := fst enc (encProd encBool encBits)
  let q := snd enc (encProd encBool encBits)
  have ht := htick.comp ((hk.comp p).prod ((hs.comp p).prod q))
  have h := senderScheduleWord_lift w (uniform_senderCoins w v).width (tick := fun x => tick (k x) (st x)) hk hy hm' ht
  have hh := (cache_normalize u.addr u.ans).comp
    (g := fun x => (k x,dropDelimited (payload (st x))))
    (hk.prod (ComputableInPolyTime.dropDelimited.comp (payload_ppt.comp hs)))
  let yes := (bitsCons (const true) h.fst').prod (bitsAppend (ComputableInPolyTime.delimit.comp h.snd') hh)
  have wr : HasWidth (fun k => partyReply (F k) (D k)) := by
    simpa only [HasWidth,partyReply_width] using unary_add' (const 2) (unary_mul' w.n w.message)
  let no := (bitsCons (const false) ((bitsReplicate false).comp (wr.comp hk))).prod
    (bitsAppend (ComputableInPolyTime.delimit.comp hy) hh)
  exact ((headD false (encA := encBool)).comp hm).ite yes no

theorem senderStep_network (u : PublicWords sidCode coords sid)
    (port : KeyReplyPort F)
    (circuit : DoubleCircuit encUnary (Sid := fun _ => Sid) (s := fun _ => s)
      (fun _ => sidCode) coords (fun _ => sid))
    (p : Polynomial ℕ) (w : FieldWidths F D T) (v : FieldValidity F D T)
    (hd : ComputableInPolyTime (fun k => word (senderCode D T k) (d k)) encUnary encBits)
    (tick : ℕ → Word → Bool → Word → Word × Word)
    (htick : ComputableInPolyTime (fun p : ℕ × Word × Bool × Word =>
      tick p.1 p.2.1 p.2.2.1 p.2.2.2)
      (encProd encUnary (encProd encBits (encProd encBool encBits))) (encProd encBits encBits))
    (hexact : ∀ k raw b mem,
      let c := (senderLocal (senderCode D T) d k raw).1
      let tab := deckTables (code := fun _ => sidCode) (C := coords) (sid := fun _ => sid)
        k (parseHeader port k raw) c sid
      let out := KeyMemory.tickAt tab.main tab.bind ⟨tab.first,tab.challenge⟩ b mem
      tick k raw b (word (senderCode D T k) (c,mem)) =
        (word (realReply (F k) (D k)) out.1,word (senderCode D T k) (c,out.2))) :
    IsOraclePPTOn testEnc (encProd encBits encBits)
      (senderStep I D sid (senderCode D T) d port circuit p (.inl (.inr ()))) := by
  have hk : ComputableInPolyTime (fun x : TestInput => x.1.secParam) testEnc encUnary := by
    unfold testEnc encHandlerCall
    fun_prop
  have ht : ComputableInPolyTime (fun x : TestInput => x.2.2) testEnc encBits := by
    unfold testEnc encHandlerCall
    fun_prop
  have hm : ComputableInPolyTime (fun x : TestInput => x.2.1.2) testEnc encBits := by
    unfold testEnc encHandlerCall
    fun_prop
  refine (senderSchedule_ppt D T sid d u w v hd tick htick hk ht hm).isOraclePPTOn.of_eq ?_
  intro x
  exact (senderSchedule_eq I D T sid d port circuit p tick x.1 x.2.2 x.2.1.2
    (hexact x.1.secParam x.2.2)).symm

end EchoOT.BatchOT.Global.M6Profile
