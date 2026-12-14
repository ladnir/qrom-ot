import EchoOT.Compressed.AsymSizes38

/-! # Uniform word kernels for binary row encryption -/
noncomputable section
namespace EchoOT.BatchOT.FS.Growing38
open EchoOT.BatchOTq Cslib Cslib.Quantum Cslib.Crypto CorruptSender
open Cslib.Crypto.Protocols.UC Cslib.Crypto.Protocols.UC.Quantum
open scoped NNReal
open Filter
open Asym Asym.Narrow
open Turing.MultiTapeTM ComputableInPolyTime

namespace Kernel
abbrev W := List Bool
abbrev Pub := ℕ × W × W × ℕ
abbrev Body := ℕ × Bool × W × W × W × ℕ
abbrev Dec := ℕ × Bool × W × W × ℕ
abbrev encPub := encProd encUnary (encProd encBits (encProd encBits encUnary))
abbrev encBody := encProd encUnary (encProd encBool (encProd encBits
   (encProd encBits (encProd encBits encUnary))))
abbrev encDec := encProd encUnary (encProd encBool (encProd encBits (encProd encBits encUnary)))
structure Algorithms where
  pub : Pub → Bool
  head : Pub → Bool
  body : Body → Bool
  dec : Dec → Bool

structure Efficient (a : Algorithms) : Prop where
  pub : ComputableInPolyTime a.pub encPub encBool
  head : ComputableInPolyTime a.head encPub encBool
  body : ComputableInPolyTime a.body encBody encBool
  dec : ComputableInPolyTime a.dec encDec encBool

open Overlay.Sender.Delivery (branchBit bitBranch)
def raw {m : ℕ} (x : Bits m) := List.ofFn ((bitsCode m).enc x)
def coin {m : ℕ} (x : Bits m) := (ofBits (raw x)).bits
def setup (k : ℕ) (x : Bits (aSize k)) :=
  List.ofFn (bitVecEquiv _ (extend (bitsCode (aSize k)) (answers k) x))

def row (a : Algorithms) : Row where
  pub k A r j := bitBranch (a.pub (k,setup k A,coin r,j.val))
  head k A r j := bitBranch (a.head (k,setup k A,coin r,j.val))
  body k b K l r j := bitBranch (a.body (k,branchBit b,raw K,raw l,coin r,j.val))
  dec k s c b j := bitBranch (a.dec (k,branchBit b,coin s,List.ofFn ((ctCode k).enc c),j.val))

end Kernel

end EchoOT.BatchOT.FS.Growing38
