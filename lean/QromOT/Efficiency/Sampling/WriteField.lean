import QromOT.Efficiency.Sampling.WriteRows
import QromOT.Efficiency.Simulator.ReadAddress
import QromOT.Efficiency.Honest.Field

/-! # Encoding a main entry and its port and session fields -/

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

def padding (P : Params) : ℕ :=
  BitCode.supWidth GlobalLayout.portIndex (fun g => BitCode.bits (g.inputBits P)) -
    HashPort.main.inputBits P

structure FieldCode {Y : ℕ → Type} (cy : ∀ k, BitCode (Y k))
    (output : ∀ k, Y k → List Bool) where
  run : ℕ × List Bool → List Bool
  ppt : ComputableInPolyTime run (encProd encUnary encBits) encBits
  exact : ∀ k v, run (k,word (cy k) v) = output k v

theorem FieldCode.apply {Y : ℕ → Type} {cy : ∀ k, BitCode (Y k)}
    {output : ∀ k, Y k → List Bool} (a : FieldCode cy output)
    (hk : ComputableInPolyTime k enc encUnary) {y : ∀ x, Y (k x)}
    (hy : ComputableInPolyTime (fun x => word (cy (k x)) (y x)) enc encBits) :
    ComputableInPolyTime (fun x => output (k x) (y x)) enc encBits :=
  (a.ppt.comp (hk.prod hy)).of_enc_eq fun _ => congrArg encBits (a.exact _ _).symm

def valBits (P : Params) (d : Dom) (y : P.Out d) :=
  List.ofFn (bitVecEquiv P.w (P.enc d y))

structure WriteFields (F : ℕ → Params) (D : ∀ k, CertifiedNetworkCodecs.Fields (F k)) where
  alg : Algebra F D
  rows : ComputableInPolyTime (fun k => Fintype.card (F k).Row) encUnary encUnary
  addr : ComputableInPolyTime (fun k => bits (F k).Addr) encUnary encUnary
  extra : ComputableInPolyTime (fun k => padding (F k)) encUnary encUnary
  width : ComputableInPolyTime (fun k => GlobalLayout.answerBits (F k) - (F k).w) encUnary encUnary
  h : FieldCode (fun k => (F k).padCode) (fun k => valBits (F k) .addrH)
  f : FieldCode (fun k => (F k).keyCode) (fun k => valBits (F k) .addrF)

theorem main_entry (sid : Sid) (w : WriteFields F D)
    (hk : ComputableInPolyTime k enc encUnary)
    (a : ∀ x, (F (k x)).Addr) (v : ∀ x, (F (k x)).Val (a x))
    (ha : ComputableInPolyTime (fun x => addrWord (a x)) enc encBits)
    (hv : ComputableInPolyTime (fun x => mainWord (a x) (v x)) enc encBits) :
    ComputableInPolyTime (fun x =>
      entryEnc (F (k x)) sid ⟨(⟨.main,a x⟩ : Key _),v x⟩) enc encBits := by
  have hu : ComputableInPolyTime (fun x => keyWord sid (a x)) enc encBits := by
    refine (packedReadAddress_ppt sid .main ha (w.extra.comp hk)).of_enc_eq ?_
    intro x
    exact congrArg encBits (encode_readAddress (P := F (k x)) sid .main (code _ (a x)))
  refine (bitsAppend (bitsAppend hu hv) ((bitsReplicate false).comp
    (w.width.comp hk))).of_enc_eq ?_
  intro x
  exact congrArg encBits (entry_shape sid (a x) (v x))

end QromOT.BatchOT.Global.CertifiedRows
