import QromOT.Efficiency.Reduction.Codec.TableRead
import QromOT.Efficiency.Honest.PayloadRecvPPT

/-! Evaluate each payload address directly in the fixed classical bank. -/
namespace QromOT.BatchOT.Global.CertifiedFixedCodec

open Cslib Cslib.Quantum Cslib.Crypto.Protocols.UC.Quantum
open QromOT.BatchOTq AuthenticatedLayout Compact CertifiedNetworkCodecs CertifiedNetworkPorts
open HonestQPTState (TapeFields rows)
open HonestQPTPayload HonestQPTField
open HonestQPTFrame (FieldWidths)
open HonestQPTFirst (LocalWidths)
open Turing.MultiTapeTM ComputableInPolyTime

variable {Sid : Type} [Session Sid] {F : ℕ → Params}
  {T : ∀ k, TapeFields (F k)} {D : ∀ k, Fields (F k)}

def fixedPayloadEntry {X : Type} (sid : Sid) (eval : X → Word → Word) (x : X)
    (A : Algebra F D) (B : Crypto F D T) (k j : ℕ) (seed branch labels salt cipher : Word) : Word :=
  payloadEntry A B k (chosenCipher (F k) (D k) cipher (choiceBit branch j) j)
    (fixedRead sid .main eval x (GlobalLayout.addressBits (F k) Sid) (F k).w
      (recvAddr A B k j seed branch labels salt))

theorem fixedPayloadEntry_lift {X Y : Type} {enc : X ↪ Word} {i : Y ↪ Word}
    (sid : Sid) {eval : X → Word → Word}
    (he : ComputableInPolyTime (Function.uncurry eval) (encProd enc encBits) encBits)
    (A : Algebra F D) (B : Crypto F D T) (w : FieldWidths F D T) (wa : LocalWidths F)
    (aw : ComputableInPolyTime (fun k => GlobalLayout.addressBits (F k) Sid) encUnary encUnary)
    (nw : ComputableInPolyTime (fun k => (F k).w) encUnary encUnary)
    {x : Y → X} {k j : Y → ℕ} {seed branch labels salt cipher : Y → Word}
    (hx : ComputableInPolyTime x i enc) (hk : ComputableInPolyTime k i encUnary)
    (hj : ComputableInPolyTime j i encUnary) (hs : ComputableInPolyTime seed i encBits)
    (hb : ComputableInPolyTime branch i encBits) (hl : ComputableInPolyTime labels i encBits)
    (ht : ComputableInPolyTime salt i encBits) (hc : ComputableInPolyTime cipher i encBits) :
    ComputableInPolyTime (fun y => fixedPayloadEntry sid eval (x y) A B (k y) (j y)
      (seed y) (branch y) (labels y) (salt y) (cipher y)) i encBits :=
  payloadEntry_lift A B hk (chosenCipher_lift w hk hj hc (choiceBit_lift hb hj))
    (fixedRead_ppt sid .main he hx (aw.comp hk) (nw.comp hk)
      (recvAddr_lift A B w wa hk hj hs hb hl ht))

theorem fixedPayloadEntry_exact {X : Type} (sid : Sid) (eval : X → Word → Word)
    (A : Algebra F D) (B : Crypto F D T) (k : ℕ) (x : X) (tab : Sid → FixedTables.Tables (F k))
    (exactEval : ∀ a : Key (F k), eval x (List.ofFn (encodeAddress sid a)) =
      List.ofFn (encodeAnswer (Sid := Sid) a (readTables tab (sid,a))))
    (j : Fin (F k).n) (r : RecvCoins (F k)) (σ : (F k).Choice) (labels : (F k).Row → (F k).L)
    (Y : (F k).Flight6) :
    fixedPayloadEntry sid eval x A B k j.val (word (D k).outSeed r.ab) (word (choice (F k)) σ)
      (word (rows (F k) (F k).labCode) labels) (word (F k).outSaltCode Y.1)
      (word (pairs (F k) (D k)) Y.2) = word (D k).message (outVector k (tab sid).main r σ labels Y j) := by
  simp only [fixedPayloadEntry,choiceBit_exact,chosenCipher_exact,recvAddr_exact]
  let y := mix ((F k).outRow r.ab j) labels
  let a : (F k).Addr := ⟨.out,(Y.1,j,σ j + (σ j + (F k).π y),y)⟩
  have hr := fixedRead_exact (F := fun _ : Unit => F k) sid (fun _ => eval x) (fun _ => tab)
    (fun _ => exactEval) () ⟨.main,a⟩ (code (F k).Addr a)
    (mainEnc (F k) a ((tab sid).main a)) rfl rfl
  change fixedRead sid .main eval x (GlobalLayout.addressBits (F k) Sid) (F k).w
    (List.ofFn (code (F k).Addr a)) = _ at hr
  rw [show HonestQPTOrder.addrWord a = List.ofFn (code (F k).Addr a) from rfl, hr]
  exact receiverPayloadEntry_exact A B k (tab sid).main r σ labels Y j

end QromOT.BatchOT.Global.CertifiedFixedCodec
