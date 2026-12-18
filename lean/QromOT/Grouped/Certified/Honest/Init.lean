import QromOT.Grouped.Certified.Honest.InitAux.Codes
import QromOT.Grouped.Certified.Lowered
import QromOT.Grouped.Certified.Instance.Setup
import QromOT.Grouped.Certified.Instance.Party

/-! # X2i: the `init` field of the honest certificate

The elementary real machine `bindTarget ((realL E sid port external party).protocol k) k C`
initializes exactly as `(E k).real` (`bindTarget` and `lowerProtocol` keep `init`), for every
corruption set `C`: it draws the coin pair and stores it in an otherwise initial memory
(`realL_init`, from `Sample.real_init`).

By `State.memOf_word`, the memory word of that state is the coin word followed by the fixed word
`State.restDefault`, so the encoded initialization is the exact coin sampler `realCoins_exact`
followed by a polynomial-time append (`Sample.init_ppt_of_coins`): `honest_initL` is the `init`
field of `DepQPTCertificate` for any codec with `(codec k C).enc = word (memoryCodeX2.code k)`
(for example `HonestQPTState.wordCodec (memoryCodeX2.code k) (memoryCodeX2.dflt k)`).
`honest_init_ppt` is the same statement for the
concrete encoding, setup port and party port of `Honest/Main.lean`.
-/
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1600000
set_option synthInstance.maxSize 4096
namespace QromOT.BatchOT.Grouped.Lattice.Certified
open Cslib Cslib.Probability Cslib.Quantum Cslib.Crypto Cslib.Crypto.Protocols.UC
open Cslib.Crypto.Protocols.UC.Quantum
open Cslib.Crypto.Protocols.UC.Quantum.Computational
open QromOT.BatchOTq QromOT.BatchOT.Grouped.Shape QromOT.BatchOT.Grouped.Shape.Encoding
open FS.Growing FS.Growing.Regev
open Turing.MultiTapeTM ComputableInPolyTime
open QromOT.BatchOT.Global
open CertifiedNetworkPorts (word)

variable {Sid : Type} (E : ∀ k, (shape k).Encoding Sid) (sid : Sid)
variable (port : SetupPort E)
variable {AQ AR : ℕ → Type} {LA : (k : ℕ) → ℕ → AQ k → Type}
  (external : Presentation (fun k => LA k k) (fun k => netSpec (AQ k) (AR k)))
variable (party : PartyPort)

/-- The elementary real machine draws the coin pair, for every corruption set. -/
theorem realL_init (k : ℕ) (C : Finset (Fin 2)) :
    (Quantum.GlobalPort.bindTarget
      ((realL E sid port (LA := LA) external party).protocol k) k C).init =
      FourWay.Sample.memOf k <$> FourWay.Sample.realCoins k :=
  FourWay.Sample.real_init E sid k k C

/-- **X2i**: the encoded initialization of the elementary real machine is uniform strict PPT
(the `init` field of `DepQPTCertificate` for the memory code `memoryCodeX2`). -/
theorem honest_initL :
    IsPPTOn (encPPTParam 2) encBits (fun p =>
      word (memoryCodeX2.code p.secParam) <$>
        (Quantum.GlobalPort.bindTarget
          ((realL E sid port (LA := LA) external party).protocol p.secParam)
          p.secParam p.corrupted).init) := by
  have hk : ComputableInPolyTime (fun p : PPTParam 2 => p.secParam) (encPPTParam 2) encUnary := by
    fun_prop
  refine FourWay.Sample.init_ppt_of_coins
    (fun p => (Quantum.GlobalPort.bindTarget
      ((realL E sid port (LA := LA) external party).protocol p.secParam)
      p.secParam p.corrupted).init)
    (fun p => word (memoryCodeX2.code p.secParam)) (fun p => FourWay.Sample.memOf p.secParam)
    (fun p => by rw [realL_init])
    (fun x => x.2 ++ word (FourWay.State.restCode x.1.secParam)
      (FourWay.State.restDefault.val x.1.secParam))
    (bitsAppend (snd _ _) (FourWay.State.restDefault.ppt.comp (hk.comp (fst _ _))))
    (fun p rs => FourWay.State.memOf_word p.secParam rs)

end QromOT.BatchOT.Grouped.Lattice.Certified

namespace QromOT.BatchOT.Grouped.Lattice.FourWay
open Cslib Cslib.Probability Cslib.Quantum Cslib.Crypto Cslib.Crypto.Protocols.UC
open Cslib.Crypto.Protocols.UC.Quantum
open Cslib.Crypto.Protocols.UC.Quantum.Computational
open QromOT.BatchOTq QromOT.BatchOT.Grouped.Shape
open Certified
open Turing.MultiTapeTM
open QromOT.BatchOT.Global.CertifiedNetworkPorts (word)

variable {Sid : Type} [Global.Session Sid] (sid : Sid)
variable {AQ AR : ℕ → Type} {LA : (k : ℕ) → ℕ → AQ k → Type}
  (external : Presentation (fun k => LA k k) (fun k => netSpec (AQ k) (AR k)))

/-- **X2i** for the concrete four-way family of `honest_certificateL`: the `init` field of its
`DepQPTCertificate` with the memory code `memoryCodeX2`. -/
theorem honest_init_ppt :
    IsPPTOn (encPPTParam 2) encBits (fun p =>
      word (memoryCodeX2.code p.secParam) <$>
        (Quantum.GlobalPort.bindTarget
          ((realL encoding sid setupPort (LA := LA) external partyPort).protocol p.secParam)
          p.secParam p.corrupted).init) :=
  honest_initL encoding sid setupPort external partyPort

/-- **The `init` field** of a `DepQPTCertificate` for the family of `honest_certificateL`, for any
codec writing the memory with `memoryCodeX2`. -/
theorem honest_init_codec
    (codec : DepQStateCodec (fun k C => Quantum.GlobalPort.bindTarget
      ((realL encoding sid setupPort (LA := LA) external partyPort).protocol k) k C))
    (hc : ∀ k C s, (codec k C).enc s = word (memoryCodeX2.code k) s) :
    IsPPTOn (encPPTParam 2) encBits (fun p => (codec p.secParam p.corrupted).enc <$>
      (Quantum.GlobalPort.bindTarget
        ((realL encoding sid setupPort (LA := LA) external partyPort).protocol p.secParam)
        p.secParam p.corrupted).init) := by
  have h : (fun p : PPTParam 2 => (codec p.secParam p.corrupted).enc <$>
      (Quantum.GlobalPort.bindTarget
        ((realL encoding sid setupPort (LA := LA) external partyPort).protocol p.secParam)
        p.secParam p.corrupted).init) = fun p => word (memoryCodeX2.code p.secParam) <$>
      (Quantum.GlobalPort.bindTarget
        ((realL encoding sid setupPort (LA := LA) external partyPort).protocol p.secParam)
        p.secParam p.corrupted).init :=
    funext fun p => congrArg (· <$> _) (funext (hc p.secParam p.corrupted))
  rw [h]
  exact honest_init_ppt sid external

end QromOT.BatchOT.Grouped.Lattice.FourWay
