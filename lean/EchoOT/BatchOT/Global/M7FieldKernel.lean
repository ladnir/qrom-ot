import EchoOT.BatchOT.Global.M7FieldAlgebra
import EchoOT.Compressed.AsymRegev38

/-! Uniform word kernels for public key generation, encryption and decryption. -/

noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxRecDepth 8192
set_option maxHeartbeats 3500000
namespace EchoOT.BatchOT.Global.M7Field

open Cslib Cslib.Crypto.Protocols.UC Cslib.Crypto.Protocols.UC.Quantum
open Turing.MultiTapeTM ComputableInPolyTime
open FS.Growing38 FS.Asym.Narrow.Binary38 EchoOT.BatchOTq M6PartyUniform
open M6NetworkPorts (word)
open M6HonestQPTField
open FS.Asym.Narrow.Overlay.Sender.Delivery (branchBit bitBranch branchBit_bitBranch)

def emit (m : ℕ) (f : ℕ → Bool) : List Bool := (List.range m).map f

theorem emit_ppt {I : Type} {c : I ↪ List Bool} {m : I → ℕ} {f : I × ℕ → Bool}
    (hm : ComputableInPolyTime m c encUnary) (hf : ComputableInPolyTime f (encProd c encUnary) encBool) :
    ComputableInPolyTime (fun x => emit (m x) (fun j => f (x,j))) c encBits :=
  listToBits.comp (mapWith hf id' (range.comp hm))

theorem emit_word (m : ℕ) (f : ℕ → Bool) :
    emit m f = word (bitsCode m) (fun j => bitBranch (f j.val)) := by
  change emit m f = List.ofFn ((bitsCode m).enc _)
  rw [code_bits]
  simp only [branchBit_bitBranch]
  rw [emit, List.map_range_eq_ofFn]

def keyProgram : Program (ℕ × Two) Word (encProd encUnary encTwo) encBits where
  run x := emit (keySize x.1) (fun j => Regev.pub (x.1,x.2.1,(ofBits x.2.2).bits,j))
  ppt := by
    let e := encProd encUnary encTwo
    have hk := ComputableInPolyTime.fst e encUnary
    have hx := id'.comp hk
    have hj := ComputableInPolyTime.snd e encUnary
    exact emit_ppt (keySize_ppt.comp (ComputableInPolyTime.fst _ _)) (Regev.pub_ppt.comp
      (hx.fst'.prod (hx.snd'.fst'.prod ((natBits.comp (bitsToNat.comp hx.snd'.snd')).prod hj))))

theorem keyProgram_exact (k : ℕ) (a : Bits (aSize k)) (r : Bits (kcSize k)) :
    keyProgram.run (k,mainWord (params Regev.scheme k) .setupRow a,word (T Regev.scheme k).keygen r) =
      word (bitsCode (keySize k)) (Regev.scheme.pub k a r) := by
  change emit (keySize k) (fun j => Regev.pub (k,Kernel.setup k a,Kernel.coin r,j)) = _
  exact emit_word _ _

def encWord (x : ℕ × Six) : Word :=
  let k := x.1
  let a := x.2.1
  let keys := x.2.2.2.1
  let labels := x.2.2.2.2.1
  let coins := (ofBits x.2.2.2.2.2.2).bits
  emit (uSize k) (fun j => Regev.head (k,a,coins,j)) ++
    (emit (vSize k) (fun j => Regev.body (k,false,keys.take (keySize k),labels.take (label k),coins,j)) ++
     emit (vSize k) (fun j => Regev.body (k,true,keys.drop (keySize k),labels.drop (label k),coins,j)))

theorem encWord_ppt : ComputableInPolyTime encWord (encProd encUnary encSix) encBits := by
  let e := encProd encUnary encSix
  have hk := ComputableInPolyTime.fst encUnary encSix
  have hi := ComputableInPolyTime.fst e encUnary
  have hj := ComputableInPolyTime.snd e encUnary
  have hx := id'.comp hi
  have hki := hx.fst'
  have hfields := hx.snd'
  have hc := natBits.comp (bitsToNat.comp hfields.snd'.snd'.snd'.snd'.snd')
  have hs := hfields.snd'.snd'.fst'
  have hl := hfields.snd'.snd'.snd'.fst'
  have hhead := emit_ppt (uSize_ppt.comp hk) (Regev.head_ppt.comp
    (hki.prod (hfields.fst'.prod (hc.prod hj))))
  have hbody (b : Bool) {s l : (ℕ × Six) × ℕ → Word}
      (hs : ComputableInPolyTime s (encProd e encUnary) encBits)
      (hl : ComputableInPolyTime l (encProd e encUnary) encBits) :
      ComputableInPolyTime (fun x : ℕ × Six => emit (vSize x.1)
        (fun j => Regev.body (x.1,b,s (x,j),l (x,j),(ofBits x.2.2.2.2.2.2).bits,j)))
        e encBits :=
    emit_ppt (vSize_ppt.comp hk) (Regev.body_ppt.comp
      (hki.prod ((const b).prod (hs.prod (hl.prod (hc.prod hj))))))
  unfold encWord
  apply bitsAppend hhead
  apply bitsAppend
  · refine hbody false
      (s := fun p => p.1.2.2.2.1.take (keySize p.1.1))
      (l := fun p => p.1.2.2.2.2.1.take (label p.1.1)) ?_ ?_
    · exact bitsTakeWithInput hs (keySize_ppt.comp hki)
    · exact bitsTakeWithInput hl (label_ppt.comp hki)
  · refine hbody true
      (s := fun p => p.1.2.2.2.1.drop (keySize p.1.1))
      (l := fun p => p.1.2.2.2.2.1.drop (label p.1.1)) ?_ ?_
    · exact bitsDropWithInput hs (keySize_ppt.comp hki)
    · exact bitsDropWithInput hl (label_ppt.comp hki)

def encProgram : Program (ℕ × Six) Word (encProd encUnary encSix) encBits :=
  ⟨encWord, encWord_ppt⟩

theorem twoWords {X : Type} (c : BitCode X) (x : Fin 2 → X) :
    word (c.pi 2) x = word c (x 0) ++ word c (x 1) := by
  rw [M6SimQPT.packed_vector]
  rw [show List.finRange 2 = [0,1] by decide]
  simp

theorem takeTwo {m : ℕ} (x : ZMod 2 → Bits m) :
    (word ((bitsCode m).pi 2) x).take m = word (bitsCode m) (x 0) := by
  rw [twoWords]
  exact List.take_left' ((length_word (bitsCode m) (x 0)).trans (bits_width m))

theorem dropTwo {m : ℕ} (x : ZMod 2 → Bits m) :
    (word ((bitsCode m).pi 2) x).drop m = word (bitsCode m) (x 1) := by
  rw [twoWords]
  exact List.drop_left' ((length_word (bitsCode m) (x 0)).trans (bits_width m))

theorem encProgram_exact (k : ℕ) (a : Bits (aSize k)) (d : Bits 0)
    (keys : ZMod 2 → Bits (keySize k)) (labels : ZMod 2 → Bits (label k))
    (offsets : ZMod 2 → Bits 0) (coins : Bits (ecSize k)) :
    encProgram.run (k,mainWord (params Regev.scheme k) .setupRow a,
      mainWord (params Regev.scheme k) .setupShared d, word ((bitsCode (keySize k)).pi 2) keys,
      word ((bitsCode (label k)).pi 2) labels, word ((bitsCode 0).pi 2) offsets,
      word (bitsCode (ecSize k)) coins) =
      word (ctCode k) ((params Regev.scheme k).encrypt a d keys labels offsets coins) := by
  simp only [encProgram, encWord, takeTwo, dropTwo, ctCode, word_prod]
  rw [emit_word, emit_word, emit_word]
  rfl

def decProgram : Program (ℕ × Five) Word (encProd encUnary encFive) encBits where
  run x := emit (label x.1) (fun j => Regev.dec
    (x.1,branch x.2.2.2.2.1,(ofBits x.2.2.1).bits,x.2.2.2.1,j))
  ppt := by
    let e := encProd encUnary encFive
    have hx := id'.comp (ComputableInPolyTime.fst e encUnary)
    have hj := ComputableInPolyTime.snd e encUnary
    have hf := hx.snd'.snd'
    exact emit_ppt (label_ppt.comp (ComputableInPolyTime.fst _ _)) (Regev.dec_ppt.comp
      (hx.fst'.prod ((branch_lift hf.snd'.snd'.fst').prod
        ((natBits.comp (bitsToNat.comp hf.fst')).prod (hf.snd'.fst'.prod hj)))))

theorem decProgram_exact (k : ℕ) (a : Bits 0) (coins : Bits (kcSize k)) (ct : CT k)
    (b : ZMod 2) (o : Bits 0) :
    decProgram.run (k,mainWord (params Regev.scheme k) .setupShared a,word (bitsCode (kcSize k)) coins,
      word (ctCode k) ct,word zmod2Code b,word (bitsCode 0) o) =
      word (bitsCode (label k)) (Regev.scheme.dec k coins ct b) := by
  have hb : branch (word zmod2Code b) = branchBit b := by fin_cases b <;> rfl
  change emit (label k) (fun j => Regev.dec
    (k,branch (word zmod2Code b),Kernel.coin coins,word (ctCode k) ct,j)) = _
  rw [hb, emit_word]
  rfl

end EchoOT.BatchOT.Global.M7Field
