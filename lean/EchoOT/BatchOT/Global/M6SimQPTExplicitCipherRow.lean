import EchoOT.BatchOT.Global.M6SimQPTReceiverFlightOutput
import EchoOT.BatchOT.Global.M6HonestQPTRowCipher

/-! # The native universal row cipher uses the shared field primitives -/

noncomputable section
set_option backward.isDefEq.respectTransparency false
namespace EchoOT.BatchOT.Global.M6SimQPTExplicit

open Cslib Cslib.Crypto.Protocols.UC Cslib.Crypto.Protocols.UC.Quantum
open EchoOT.BatchOTq Compact Receiver.Glue
open M6NetworkPorts M6NetworkCodecs M6HonestQPTField M6HonestQPTState
open Turing.MultiTapeTM ComputableInPolyTime

variable {F : ℕ → Params} {D : ∀ k, Fields (F k)} {T : ∀ k, TapeFields (F k)}
  (A : Algebra F D) (B : Crypto F D T)

private theorem twoWords {X : Type} (c : BitCode X) (x : Fin 2 → X) :
    word (c.pi 2) x = word c (x 0) ++ word c (x 1) := by
  rw [M6SimQPT.packed_vector]
  have h : List.finRange 2 = [0,1] := by decide
  rw [h]
  simp
theorem receiver_cipher_exact (k : ℕ) (bank : (F k).Table) (K : (F k).Flight1)
    (r : (F k).Row → (F k).L) (ρ : (F k).Seed) (ξ : RCoin (F k)) (i : (F k).Row) :
    senderCipher A B k (mainWord (F k) .setupRow (bank.setup i))
      (mainWord (F k) .setupShared bank.shared) (word ((F k).keyCode.pi 2) (Sender.key bank K i))
      (word (F k).labCode (r i)) (word (F k).labCode (bank.gamma ρ))
      (word (F k).offsetCode ξ.1) (word (F k).offsetCode ξ.2.1) (word (T k).encryption (ξ.2.2 i)) =
      word (F k).rowCtCode (univCt bank K r ρ ξ.1 ξ.2.1 ξ.2.2 i) := by
  have hl : word ((F k).labCode.pi 2) (fun a : ZMod 2 => r i + a • bank.gamma ρ) =
      word (F k).labCode (r i) ++ word (F k).labCode (r i + bank.gamma ρ) := by
    rw [twoWords]
    change word _ (r i + (0 : ZMod 2) • bank.gamma ρ) ++ word _ (r i + (1 : ZMod 2) • bank.gamma ρ) = _
    rw [zero_smul,add_zero,one_smul]
  have ho : word ((F k).offsetCode.pi 2) ((F k).offset ξ.1 ξ.2.1) =
      word (F k).offsetCode ξ.1 ++ word (F k).offsetCode ξ.2.1 := by
    have hn : (1 : ZMod 2) ≠ 0 := by decide
    rw [twoWords]
    change word _ ((F k).offset ξ.1 ξ.2.1 0) ++ word _ ((F k).offset ξ.1 ξ.2.1 1) = _
    simp [Params.offset,hn]
  rw [senderCipher,A.labAdd.exact,← hl,← ho,B.encrypt_exact]
  rfl

variable {X : Type} {i : X ↪ List Bool} {k : X → ℕ}

include A B in
theorem receiver_cipher_ppt (bank : (a : X) → (F (k a)).Table)
    (K : (a : X) → (F (k a)).Flight1) (r : (a : X) → (F (k a)).Row → (F (k a)).L)
    (ρ : (a : X) → (F (k a)).Seed) (ξ : (a : X) → RCoin (F (k a))) (j : (a : X) → (F (k a)).Row)
    (hk : ComputableInPolyTime k i encUnary)
    (a : ComputableInPolyTime (fun x => mainWord (F (k x)) .setupRow ((bank x).setup (j x))) i encBits)
    (b : ComputableInPolyTime (fun x => mainWord (F (k x)) .setupShared (bank x).shared) i encBits)
    (keys : ComputableInPolyTime (fun x => word ((F (k x)).keyCode.pi 2) (Sender.key (bank x) (K x) (j x))) i encBits)
    (label : ComputableInPolyTime (fun x => word (F (k x)).labCode (r x (j x))) i encBits)
    (tweak : ComputableInPolyTime (fun x => mainWord (F (k x)) .tweakExp ((bank x).tweakExp (ρ x))) i encBits)
    (d0 : ComputableInPolyTime (fun x => word (F (k x)).offsetCode (ξ x).1) i encBits)
    (d1 : ComputableInPolyTime (fun x => word (F (k x)).offsetCode (ξ x).2.1) i encBits)
    (coins : ComputableInPolyTime (fun x => word (T (k x)).encryption ((ξ x).2.2 (j x))) i encBits) :
    ComputableInPolyTime (fun x => word (F (k x)).rowCtCode
      (univCt (bank x) (K x) (r x) (ρ x) (ξ x).1 (ξ x).2.1 (ξ x).2.2 (j x))) i encBits := by
  have hγ : ComputableInPolyTime (fun x => word (F (k x)).labCode ((bank x).gamma (ρ x))) i encBits := by
    refine (B.tweak.ppt.comp (hk.prod tweak)).of_enc_eq fun x => ?_
    exact congrArg encBits (B.tweak_exact (k x) ((bank x).tweakExp (ρ x))).symm
  exact (senderCipher_lift A B hk a b keys label hγ d0 d1 coins).of_enc_eq fun x =>
    congrArg encBits (receiver_cipher_exact A B (k x) (bank x) (K x) (r x) (ρ x) (ξ x) (j x)).symm

end EchoOT.BatchOT.Global.M6SimQPTExplicit
