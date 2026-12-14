import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.List
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat

/-! Uniform indexed reads on fixed-width coefficient words. -/

namespace EchoOT.BatchOT.FS.Growing38.Coeff

open Cslib Turing.MultiTapeTM ComputableInPolyTime

abbrev OutIndex := ℕ × List Bool × ℕ × ℕ
abbrev encOutIndex := encProd encUnary (encProd encBits (encProd encUnary encUnary))

def outputBit (batch : ℕ → ℕ) (x : OutIndex) : Bool :=
  if x.2.2.2 < batch x.1 then x.2.2.1 == x.2.2.2
  else x.2.1.getD (x.2.2.1 * x.1 + (x.2.2.2 - batch x.1)) false

theorem outputBit_ppt {batch : ℕ → ℕ} (hb : ComputableInPolyTime batch encUnary encUnary) :
    ComputableInPolyTime (outputBit batch) encOutIndex encBool := by
  let e := encProd encBits (encProd encUnary encUnary)
  have hk := fst encUnary e
  have hi := snd encUnary e
  have hw := hi.fst'
  have hj := hi.snd'.fst'
  have hr := hi.snd'.snd'
  have hn := hb.comp hk
  refine ((unary_lt' hr hn).ite' (unary_beq hj hr)
    (bitsGetDWithInput hw (unary_add' (unary_mul' hj hk) (unary_sub' hr hn)) false)).of_enc_eq ?_
  intro x
  simp only [Function.comp_apply,decide_eq_true_eq,outputBit]


def checkBit (width : ℕ → ℕ) (x : OutIndex) : Bool :=
  x.2.1.getD (x.2.2.1 * width x.1 + x.2.2.2) false

theorem checkBit_ppt {width : ℕ → ℕ} (hp : ComputableInPolyTime width encUnary encUnary) :
    ComputableInPolyTime (checkBit width) encOutIndex encBool := by
  let e := encProd encBits (encProd encUnary encUnary)
  have hk := fst encUnary e
  have hi := snd encUnary e
  exact bitsGetDWithInput hi.fst'
    (unary_add' (unary_mul' hi.snd'.fst' (hp.comp hk)) hi.snd'.snd') false


def tweakWord (width : ℕ → ℕ) (x : ℕ × List Bool) : List Bool :=
  false :: x.2.take (width x.1)

theorem tweakWord_ppt {width : ℕ → ℕ} (hp : ComputableInPolyTime width encUnary encUnary) :
    ComputableInPolyTime (tweakWord width) (encProd encUnary encBits) encBits :=
  bitsCons (const false) (bitsTakeWithInput (snd encUnary encBits) (hp.comp (fst encUnary encBits)))


end EchoOT.BatchOT.FS.Growing38.Coeff
