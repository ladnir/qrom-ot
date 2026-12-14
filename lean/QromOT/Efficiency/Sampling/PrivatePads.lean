import QromOT.Efficiency.Reduction.Codec.HashReads
import QromOT.Efficiency.Sampling.PrivateTwice

/-! # Deriving both output pads using the programmed private reader -/

noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2000000
namespace QromOT.BatchOT.Global.CertifiedPrivate

open Cslib Cslib.Crypto.Protocols.UC.Quantum Turing.MultiTapeTM ComputableInPolyTime
open QromOT.BatchOTq AuthenticatedLayout SessionRouting Compact
open HonestQPTSparse HonestQPTRecord HonestQPTSender
open CertifiedNetworkPorts CertifiedNetworkCodecs HonestQPTState HonestQPTField HonestQPTReadWord
open HonestQPTFrame (FieldWidths)
open HonestQPTTags (CheckIndex tagVector)
open HonestQPTFirst (LocalWidths)

variable {Sid : Type} [Session Sid] {sid : Sid} {X : Type} {enc : X ↪ List Bool}
  {F : ℕ → Params} {k : X → ℕ} {tab : ∀ x, Sid → FixedTables.Tables (F (k x))}
  {D : ∀ k, Fields (F k)} {T : ∀ k, TapeFields (F k)}

open HonestQPTFrame (tapeRow tapeRow_lift tapeRow_exact)
open HonestQPTPayload QromOT.BatchOT.Passive QromOT.BatchOTq.Passive

open HonestQPTAddrWord CertifiedFixedCodec

def readPadWord (sid : Sid) (eval : X → List Bool → List Bool) (x : X)
    (A : Algebra F D) (B : Crypto F D T) (k j : ℕ)
    (seed labels delta salt bit : List Bool) :=
  let y := lamWord A k delta bit (outAgg A B k j seed labels)
  let a := addr (F k) .out (salt ++ outIndex (F k) j ++ bit ++ y)
  B.msgOut.run (k,fixedRead sid .main eval x (GlobalLayout.addressBits (F k) Sid) (F k).w a)

theorem Reader.pad_exact (r : Reader sid enc k tab) (A : Algebra F D) (B : Crypto F D T)
    (x : X) (j : Fin (F (k x)).n) (b : ZMod 2)
    (c : SendCoins (F (k x))) (ab : (F (k x)).OutSeed) (δ : (F (k x)).L) :
    readPadWord sid r.run x A B (k x) j.val (word (D (k x)).outSeed ab)
      (word (rows (F (k x)) (F (k x)).labCode) c.r) (word (F (k x)).labCode δ)
      (word (F (k x)).outSaltCode c.ζ) (word zmod2Code b) =
    word (D (k x)).message (padsAt (tab x sid).main c ab δ j b) := by
  let y := lam (F (k x)).π δ b (mix ((F (k x)).outRow ab j) c.r)
  let a : (F (k x)).Addr := ⟨.out,(c.ζ,j,b,y)⟩
  have hr := fixedRead_exact (F := fun x => F (k x)) sid r.run tab r.exactEval x
    ⟨.main,a⟩ (code (F (k x)).Addr a) (mainEnc (F (k x)) a ((tab x sid).main a)) rfl rfl
  change fixedRead sid .main r.run x (GlobalLayout.addressBits (F (k x)) Sid) (F (k x)).w
    (List.ofFn (code (F (k x)).Addr a)) = _ at hr
  simp only [readPadWord,outAgg_exact,lamWord_exact,outIndex,outIndex_exact,out_exact]
  rw [show HonestQPTOrder.addrWord a = List.ofFn (code (F (k x)).Addr a) from rfl,hr]
  exact B.msgOut_exact _ _

theorem Reader.pads (r : Reader sid enc k tab) (A : Algebra F D) (B : Crypto F D T)
    (w : FieldWidths F D T) (wa : LocalWidths F)
    (nw : ComputableInPolyTime (fun j => (F j).w) encUnary encUnary)
    (aw : ComputableInPolyTime (fun j => GlobalLayout.addressBits (F j) Sid) encUnary encUnary)
    {ab : ∀ x, (F (k x)).OutSeed} {c : ∀ x, SendCoins (F (k x))} {δ : ∀ x, (F (k x)).L}
    (hk : ComputableInPolyTime k enc encUnary)
    (ha : ComputableInPolyTime (fun x => word (D (k x)).outSeed (ab x)) enc encBits)
    (hl : ComputableInPolyTime (fun x => word (rows (F (k x)) (F (k x)).labCode) (c x).r) enc encBits)
    (hd : ComputableInPolyTime (fun x => word (F (k x)).labCode (δ x)) enc encBits)
    (ho : ComputableInPolyTime (fun x => word (F (k x)).outSaltCode (c x).ζ) enc encBits) :
    ComputableInPolyTime (fun x => word (pairs (F (k x)) (D (k x)))
      (padsAt (tab x sid).main (c x) (ab x) (δ x))) enc encBits := by
  let p := fst enc encUnary
  let j := snd enc encUnary
  let m := hk.comp p
  let run := fun (b : ZMod 2) (u : X × ℕ) => readPadWord sid r.run u.1 A B (k u.1) u.2
    (word (D (k u.1)).outSeed (ab u.1)) (word (rows (F (k u.1)) (F (k u.1)).labCode) (c u.1).r)
    (word (F (k u.1)).labCode (δ u.1)) (word (F (k u.1)).outSaltCode (c u.1).ζ) (word zmod2Code b)
  have hp (b : ZMod 2) : ComputableInPolyTime (run b) (encProd enc encUnary) encBits := by
    have hb : ComputableInPolyTime (fun _ : X × ℕ => word zmod2Code b)
        (encProd enc encUnary) encBits := const _
    have ht := lamWord_lift A m (hd.comp p) hb (outAgg_lift A B w m j (ha.comp p) (hl.comp p))
    have h := addr_lift .out wa m
      (bitsAppend (bitsAppend (bitsAppend (ho.comp p) (index_lift' w m j)) hb) ht)
    exact B.msgOut.ppt.comp (m.prod (fixedRead_ppt sid .main r.ppt p (aw.comp m) (nw.comp m) h))
  refine SimQPT.packed_vector_ppt (fun x => (D (k x)).message.pi 2)
    (fun x => padsAt (tab x sid).main (c x) (ab x) (δ x)) (w.n.comp hk) _
    (bitsAppend (hp 0) (hp 1)) ?_
  intro x i
  rw [SimQPT.packed_vector, show List.finRange 2 = [0,1] by decide]
  simp only [List.map_cons,List.map_nil,List.flatten_cons,List.flatten_nil,List.append_nil,run]
  exact congrArg₂ List.append (r.pad_exact A B x i 0 _ _ _) (r.pad_exact A B x i 1 _ _ _)

end QromOT.BatchOT.Global.CertifiedPrivate
