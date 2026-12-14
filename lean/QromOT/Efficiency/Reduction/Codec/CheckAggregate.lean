import QromOT.Efficiency.Reduction.Codec.LabelReads
import QromOT.Efficiency.Honest.TagCheckRowsPPT

namespace QromOT.BatchOT.Global.CertifiedFixedCodec

open Cslib Cslib.Quantum Cslib.Crypto.Protocols.UC.Quantum
open QromOT.BatchOTq AuthenticatedLayout CertifiedNetworkCodecs CertifiedNetworkPorts HonestQPTField
open HonestQPTTags HonestQPTAddrWord HonestQPTOrder
open HonestQPTState (TapeFields rows)
open HonestQPTFrame (FieldWidths)
open HonestQPTFirst (LocalWidths)
open Turing.MultiTapeTM ComputableInPolyTime

variable {Sid : Type} [Session Sid] {F : ℕ → Params}
  {T : ∀ k, TapeFields (F k)} {D : ∀ k, Fields (F k)}

def fixedCheckItem {X : Type} (sid : Sid) (eval : X → Word → Word) (x : X)
    (A : Algebra F D) (B : Crypto F D T) (I : CheckIndex F D) (k j : ℕ)
    (salt seed exp labels tags : Word) : Bool :=
  let v := columnAgg A B I k j exp labels
  let b := A.parity.run (k,v)
  checkBit B k (tagAt tags b j) (fixedMain sid eval x (F k) .bit
    (salt ++ seed ++ I.run k j ++ b ++ v))

theorem fixedCheckItem_lift {X Y : Type} {enc : X ↪ Word} {i : Y ↪ Word}
    (sid : Sid) {eval : X → Word → Word}
    (heval : ComputableInPolyTime (Function.uncurry eval) (encProd enc encBits) encBits)
    (A : Algebra F D) (B : Crypto F D T) (I : CheckIndex F D) (w : FieldWidths F D T)
    (aw : ComputableInPolyTime (fun k => GlobalLayout.addressBits (F k) Sid) encUnary encUnary)
    (nw : ComputableInPolyTime (fun k => (F k).w) encUnary encUnary) (wa : LocalWidths F)
    {x : Y → X} {k j : Y → ℕ} {salt seed exp labels tags : Y → Word}
    (hx : ComputableInPolyTime x i enc) (hk : ComputableInPolyTime k i encUnary)
    (hj : ComputableInPolyTime j i encUnary) (ho : ComputableInPolyTime salt i encBits)
    (hs : ComputableInPolyTime seed i encBits) (he : ComputableInPolyTime exp i encBits)
    (hl : ComputableInPolyTime labels i encBits) (ht : ComputableInPolyTime tags i encBits) :
    ComputableInPolyTime (fun y => fixedCheckItem sid eval (x y) A B I (k y) (j y)
      (salt y) (seed y) (exp y) (labels y) (tags y)) i encBool := by
  let v := columnAgg_lift A B I w hk hj he hl
  let b := A.parity.lift hk v
  exact checkBit_lift B hk (tagAt_lift hj ht b)
    (fixedMain_lift sid heval .bit aw nw wa hx hk
      (bitsAppend (bitsAppend (bitsAppend (bitsAppend ho hs) (I.ppt.comp (hk.prod hj))) b) v))

theorem fixedCheckItem_exact {X : Type} (sid : Sid) (eval : X → Word → Word) (x : X)
    (A : Algebra F D) (B : Crypto F D T) (I : CheckIndex F D) (k : ℕ)
    (tab : Sid → FixedTables.Tables (F k))
    (exactEval : ∀ a : Key (F k), eval x (List.ofFn (encodeAddress sid a)) =
      List.ofFn (encodeAnswer (Sid := Sid) a (readTables tab (sid,a))))
    (r : RecvCoins (F k)) (ρ : (F k).Seed) (f : (F k).Flight4) (j : (F k).Check) :
    let bank := (tab sid).main
    let labels := Receiver.labels bank r ρ f.1
    let v := mix (bank.columns ρ j) labels
    let b := (F k).π v
    fixedCheckItem sid eval x A B I k ((D k).checks j).val
      (word (F k).saltCode f.1.1) (word (F k).seedCode ρ)
      (mainWord (F k) .checkExp (bank ⟨.checkExp,ρ⟩))
      (word (rows (F k) (F k).labCode) labels) (word (tagVector (F k) (D k)) f.2) =
    decide (f.2 j b = bank.bit f.1.1 ρ j b v) := by
  dsimp only [fixedCheckItem]
  erw [columnAgg_exact,A.parity.exact,tagAt_exact,I.exact]
  unfold fixedMain
  rw [tag_exact]
  let v := mix ((tab sid).main.columns ρ j) (Receiver.labels (tab sid).main r ρ f.1)
  let a : (F k).Addr := ⟨.bit,(f.1.1,ρ,j,(F k).π v,v)⟩
  have hq := fixedRead_exact (F := fun _ : Unit => F k) sid (fun _ => eval x) (fun _ => tab)
    (fun _ => exactEval) () ⟨.main,a⟩ (code (F k).Addr a)
    (Compact.mainEnc (F k) a ((tab sid).main a)) rfl rfl
  change fixedRead sid .main eval x (GlobalLayout.addressBits (F k) Sid) (F k).w (addrWord a) = _ at hq
  erw [hq]
  exact checkBit_exact B k _ _

end QromOT.BatchOT.Global.CertifiedFixedCodec
