import QromOT.Efficiency.Sampling.WriteField

/-! # Per-row field computations for the two first-flight assignments -/

noncomputable section
namespace QromOT.BatchOT.Global.CertifiedRows
open Cslib Cslib.Quantum Cslib.Crypto.Protocols.UC Cslib.Crypto.Protocols.UC.Quantum
open QromOT.BatchOTq Compact AuthenticatedLayout CertifiedNetworkPorts CertifiedSetupWords
open Turing.MultiTapeTM ComputableInPolyTime CertifiedFixed
open HonestQPTOrder HonestQPTAddrWord HonestQPTRecord HonestQPTField
open SimQPT (mainWord encode_readAddress packedReadAddress_ppt)
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 750000

variable {Sid : Type} [Session Sid] {F : ℕ → Params} {D : ∀ k, CertifiedNetworkCodecs.Fields (F k)}
    {X : Type} {enc : X ↪ List Bool} {k : X → ℕ}

variable (sid : Sid) (w : WriteFields F D)
    {i : ∀ x, (F (k x)).Row}
    {f : ∀ x, (F (k x)).Flight1}
    {z : ∀ x, (F (k x)).Row → ZMod 2 → (F (k x)).Pad}
    {K : ∀ x, (F (k x)).Row → ZMod 2 → (F (k x)).Key}

include w in
theorem encodeH (a : ZMod 2) (hk : ComputableInPolyTime k enc encUnary)
    (hi : ComputableInPolyTime (fun x => word (rowCode (F (k x))) (i x)) enc encBits)
    (ht : ComputableInPolyTime (fun x => word (F (k x)).keyCode ((f x) (i x)).1) enc encBits)
    (hp : ∀ b, ComputableInPolyTime (fun x =>
      word (F (k x)).padCode (((f x) (i x)).2 b)) enc encBits)
    (hz : ComputableInPolyTime (fun x => word (F (k x)).padCode (z x (i x) a)) enc encBits) :
    ComputableInPolyTime (fun x => entryEnc (F (k x)) sid (hCell (f x) (z x) a (i x))) enc encBits := by
  refine main_entry sid w hk
    (fun x => ⟨.addrH,(i x,a,(f x (i x)).1,(f x (i x)).2 a)⟩)
    (fun x => z x (i x) a + (f x (i x)).2 (a+1)) ?_ ?_
  · refine (addr_lift .addrH w.addr hk (bitsAppend
      (bitsAppend (bitsAppend hi (const (word zmod2Code a))) ht) (hp a))).of_enc_eq ?_
    intro x
    exact congrArg encBits (h_exact (i x) a (f x (i x)).1 ((f x (i x)).2 a)).symm
  · apply w.h.apply hk (y := fun x => z x (i x) a + (f x (i x)).2 (a+1))
    exact (w.alg.padAdd.lift hk hz (hp (a+1))).of_enc_eq fun _ =>
      congrArg encBits (w.alg.padAdd.exact _ _ _).symm

include w in
theorem encodeF (a : ZMod 2) (hk : ComputableInPolyTime k enc encUnary)
    (hi : ComputableInPolyTime (fun x => word (rowCode (F (k x))) (i x)) enc encBits)
    (ht : ComputableInPolyTime (fun x => word (F (k x)).keyCode ((f x) (i x)).1) enc encBits)
    (hz : ComputableInPolyTime (fun x => word (F (k x)).padCode (z x (i x) a)) enc encBits)
    (hK : ComputableInPolyTime (fun x => word (F (k x)).keyCode (K x (i x) a)) enc encBits) :
    ComputableInPolyTime (fun x => entryEnc (F (k x)) sid (fCell (f x) (z x) (K x) a (i x))) enc encBits := by
  refine main_entry sid w hk (fun x => ⟨.addrF,(i x,a,z x (i x) a)⟩)
    (fun x => K x (i x) a - (f x (i x)).1) ?_ ?_
  · refine (addr_lift .addrF w.addr hk (bitsAppend
      (bitsAppend hi (const (word zmod2Code a))) hz)).of_enc_eq ?_
    intro x
    exact congrArg encBits (f_exact (i x) a (z x (i x) a)).symm
  · apply w.f.apply hk (y := fun x => K x (i x) a - (f x (i x)).1)
    exact (w.alg.keySub.lift hk hK ht).of_enc_eq fun _ =>
      congrArg encBits (w.alg.keySub.exact _ _ _).symm

end QromOT.BatchOT.Global.CertifiedRows
