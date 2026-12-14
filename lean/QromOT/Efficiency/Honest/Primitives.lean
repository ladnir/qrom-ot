import QromOT.Efficiency.Honest.Row

/-! Word-level primitive inputs for the actual encrypted row and column computations. -/

noncomputable section
namespace QromOT.BatchOT.Global.HonestQPTField

open Cslib Cslib.Crypto.Protocols.UC Cslib.Crypto.Protocols.UC.Quantum
open Turing.MultiTapeTM
open QromOT.BatchOT QromOT.BatchOTq CertifiedNetworkPorts HonestQPTState

abbrev VecWord (n : ℕ) := word ((BitCode.bits n).transfer (bitVecEquiv n))

/-- Output of the actual main basis port, before field conversion. -/
def mainWord (P : Params) (d : Dom) : P.Out d ↪ Word where
  toFun x := VecWord P.w (P.enc d x)
  inj' := (VecWord P.w).injective.comp (P.enc_injective d)

/-- An operation whose word input is a framed tuple of individual fields.
The tuple can include a unary security parameter and raw setup replies. -/
structure Program (X Y : Type) (encX : X ↪ Word) (encY : Y ↪ Word) where
  run : X → Y
  ppt : ComputableInPolyTime run encX encY

abbrev Two := Word × Word
abbrev Three := Word × Two
abbrev Four := Word × Three
abbrev Five := Word × Four
abbrev Six := Word × Five

abbrev encTwo := encProd encBits encBits
abbrev encThree := encProd encBits encTwo
abbrev encFour := encProd encBits encThree
abbrev encFive := encProd encBits encFour
abbrev encSix := encProd encBits encFive

/-- Lattice and expansion primitives on exactly the fields the OT code reads.
There is one uniform program per deterministic primitive. -/
structure Crypto (F : ℕ → Params) (D : ∀ k, CertifiedNetworkCodecs.Fields (F k)) (T : ∀ k, TapeFields (F k)) where
  keyOut : Program (ℕ × Word) Word encSized encBits
  keyOut_exact : ∀ k (x : (F k).Key),
    keyOut.run (k,mainWord (F k) .addrF x) = word (F k).keyCode x
  padOut : Program (ℕ × Word) Word encSized encBits
  padOut_exact : ∀ k (x : (F k).Pad),
    padOut.run (k,mainWord (F k) .addrH x) = word (F k).padCode x
  bitOut : Program (ℕ × Word) Word encSized encBits
  bitOut_exact : ∀ k (x : ZMod 2),
    bitOut.run (k,mainWord (F k) .bit x) = word zmod2Code x
  msgOut : Program (ℕ × Word) Word encSized encBits
  msgOut_exact : ∀ k (x : (F k).M),
    msgOut.run (k,mainWord (F k) .out x) = word (D k).message x
  pubKey : Program (ℕ × Two) Word (encProd encUnary encTwo) encBits
  pubKey_exact : ∀ k (a : (F k).RowPub) (coins : (F k).KeyCoins),
    pubKey.run (k,mainWord (F k) .setupRow a,word (T k).keygen coins) =
      word (F k).keyCode ((F k).pubKey a coins)
  encrypt : Program (ℕ × Six) Word (encProd encUnary encSix) encBits
  encrypt_exact : ∀ k (a : (F k).RowPub) (d : (F k).SharedPub) (keys : ZMod 2 → (F k).Key)
    (labels : ZMod 2 → (F k).L) (offsets : ZMod 2 → (F k).Offset) (coins : (F k).EncCoins),
      encrypt.run (k,mainWord (F k) .setupRow a,mainWord (F k) .setupShared d,
        word ((F k).keyCode.pi 2) keys,word ((F k).labCode.pi 2) labels,
        word ((F k).offsetCode.pi 2) offsets,word (T k).encryption coins) =
      word (F k).rowCtCode ((F k).encrypt a d keys labels offsets coins)
  decrypt : Program (ℕ × Five) Word (encProd encUnary encFive) encBits
  decrypt_exact : ∀ k (a : (F k).SharedPub) (coins : (F k).KeyCoins) (ct : (F k).RowCt)
    (b : ZMod 2) (offset : (F k).Offset),
      decrypt.run (k,mainWord (F k) .setupShared a,word (T k).keygen coins,
        word (F k).rowCtCode ct,word zmod2Code b,word (F k).offsetCode offset) =
      word (F k).labCode ((F k).dec a ((F k).secret coins) ct b offset)
  format : Program (ℕ × Word) Bool encSized encBool
  format_exact : ∀ k (ct : (F k).RowCt),
    format.run (k,word (F k).rowCtCode ct) = (F k).formatValid ct
  column : Program (ℕ × Three) Word (encProd encUnary encThree) encBits
  column_exact : ∀ k (c : (F k).CheckVal) (j : (F k).Check) (r : (F k).Row),
    column.run (k,mainWord (F k) .checkExp c,word (F k).checkCode j,word (rowCode (F k)) r) =
      word zmod2Code ((F k).column c j r)
  outRow : Program (ℕ × Three) Word (encProd encUnary encThree) encBits
  outRow_exact : ∀ k (s : (F k).OutSeed) (j : Fin (F k).n) (r : (F k).Row),
    outRow.run (k,word (D k).outSeed s,word (outIxCode (F k)) j,word (rowCode (F k)) r) =
      word zmod2Code ((F k).outRow s j r)
  tweak : Program (ℕ × Word) Word encSized encBits
  tweak_exact : ∀ k (v : (F k).TweakVal),
    tweak.run (k,mainWord (F k) .tweakExp v) = word (F k).labCode ((F k).tweak v)

end QromOT.BatchOT.Global.HonestQPTField
