import QromOT.Efficiency.Reduction.Codec.ResponseStepPPT
import QromOT.Efficiency.Reduction.Codec.PayloadStepPPT
import QromOT.Efficiency.Reduction.Codec.TickPPT

namespace QromOT.BatchOT.Global.CertifiedFixedCodec

open Cslib Cslib.Crypto.Protocols.UC.Quantum
open QromOT.BatchOTq AuthenticatedLayout CertifiedNetworkCodecs CertifiedNetworkPorts CertifiedPartyUniform
open HonestQPTField HonestQPTTags
open HonestQPTState (TapeFields)
open HonestQPTFrame (FieldWidths)
open HonestQPTFirst (LocalWidths)
open Turing.MultiTapeTM ComputableInPolyTime

variable {Sid : Type} [Session Sid] {F : ℕ → Params}
  {T : ∀ k, TapeFields (F k)} {D : ∀ k, Fields (F k)}

def senderTickStep {X : Type} (sid : Sid) (eval : X → Word → Word) (x : X)
    (A : Algebra F D) (B : Crypto F D T) (I : CheckIndex F D) (k : ℕ) (start : Bool)
    (st : Word) : Word × Word :=
  senderTickWord (T k) (D k) st start
    (fixedRead sid .first eval x (GlobalLayout.addressBits (F k) Sid) (F k).wb)
    (senderResponseStep sid eval x A B I k) (senderPayloadStep sid eval x A B k)

theorem senderTickStep_lift {X Y : Type} {enc : X ↪ Word} {i : Y ↪ Word}
    (sid : Sid) {eval : X → Word → Word}
    (he : ComputableInPolyTime (Function.uncurry eval) (encProd enc encBits) encBits)
    (A : Algebra F D) (B : Crypto F D T) (I : CheckIndex F D) (w : FieldWidths F D T)
    (wa : LocalWidths F) (wc : HasWidth (fun k => senderCoins (F k) (T k) (D k)))
    (aw : ComputableInPolyTime (fun k => GlobalLayout.addressBits (F k) Sid) encUnary encUnary)
    (nw : ComputableInPolyTime (fun k => (F k).w) encUnary encUnary)
    {x : Y → X} {k : Y → ℕ} {start : Y → Bool} {st : Y → Word}
    (hx : ComputableInPolyTime x i enc) (hk : ComputableInPolyTime k i encUnary)
    (hb : ComputableInPolyTime start i encBool) (hs : ComputableInPolyTime st i encBits) :
    ComputableInPolyTime (fun y => senderTickStep sid eval (x y) A B I (k y) (start y) (st y))
      i (encProd encBits encBits) := by
  let p := fst i encBits
  let q := snd i encBits
  exact senderTickWord_lift w wc hk hs hb
    (fixedRead_ppt sid .first he (hx.comp p) ((aw.comp hk).comp p) ((w.digest.comp hk).comp p) q)
    (senderResponseStep_lift sid he A B I w wa wc aw nw (hx.comp p) (hk.comp p) q)
    (senderPayloadStep_lift sid he A B w wa wc aw nw (hx.comp p) (hk.comp p) q)

theorem senderTickStep_exact {X : Type} (sid : Sid) (eval : X → Word → Word)
    (x : X) (A : Algebra F D) (B : Crypto F D T) (I : CheckIndex F D) (k : ℕ)
    (tab : Sid → FixedTables.Tables (F k))
    (exactEval : ∀ a : Key (F k), eval x (List.ofFn (encodeAddress sid a)) =
      List.ofFn (encodeAnswer (Sid := Sid) a (readTables tab (sid,a))))
    (d : QromOT.BatchOT.FS.KeyMemory.Coins (F k)) (m : QromOT.BatchOT.FS.KeyMemory.Memory (F k))
    (start : Bool) :
    senderTickStep sid eval x A B I k start (word (senderPrefix (F k) (T k) (D k)) (d,m)) =
      let t := tab sid
      let r := QromOT.BatchOT.FS.KeyMemory.tickAt t.main t.bind ⟨t.first,t.challenge⟩ start m
      (word (realReply (F k) (D k)) r.1,word (senderPrefix (F k) (T k) (D k)) (d,r.2)) := by
  exact senderTickWord_exact (T k) (D k) d m (tab sid).main (tab sid).bind
    ⟨(tab sid).first,(tab sid).challenge⟩ start _ _ _
    (fixedFirst_exact sid eval x tab exactEval m.keys)
    (senderResponseStep_exact sid eval x A B I k tab exactEval d m)
    (senderPayloadStep_exact sid eval x A B k tab exactEval d m)

end QromOT.BatchOT.Global.CertifiedFixedCodec
