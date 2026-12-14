module

public import EchoOT.HonestSimulationRoleState
public import EchoOT.HonestSimulationDecisionPorts
import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Pair.Projections
import all EchoOT.LocalUC
import all EchoOT.PackedPorts
import all EchoOT.PackedCodec

/-!
# Public setup and internal mail on the native honest role

The wrapper decodes the complete public header from the retained prefix.
The actor still receives its own original capped view. Only internal
status or release replies need the entire short mailbox.
-/

public section

namespace EchoOT.HonestSimulation.Role

open LocalUC NativeImplementation NativeImplementation.Receiver
open Turing.MultiTapeTM

variable {O : Oracle} {n : ℕ}

@[expose] def publicPart (input : Word) : Word := unframe (input.drop 1)

@[expose] def localMail (input : Word) : Option Mail := decodeMail (dropFrame (input.drop 1))

theorem publicPart_polytime : ComputableInPolyTime publicPart encBits encBits :=
  ComputableInPolyTime.unframe.comp
    (ComputableInPolyTime.bitsDropWithInput ComputableInPolyTime.id' (ComputableInPolyTime.const 1))

theorem localMail_word (S : Controller O) (pub : Word) (mail : Mail)
    (fits : (LocalUC.frame pub mail).length ≤ S.receive.eval n) :
    localMail (S.read n (LocalUC.frame pub mail)) = some mail := by
  unfold localMail Controller.read
  simp only [List.drop_succ_cons, List.drop_zero, List.take_of_length_le fits]
  change decodeMail (dropFrame (encPair encBits encBits (pub,mail.word))) = some mail
  rw [dropFrame_encPair_encBits, decodeMail_word]

theorem publicPart_read (S : Controller O) (pub : Word) (mail : Mail)
    (fits : (Turing.MultiTapeTM.frame pub).length ≤ S.receive.eval n) :
    publicPart (S.read n (LocalUC.frame pub mail)) = pub := by
  unfold publicPart Controller.read
  simp only [List.drop_succ_cons, List.drop_zero]
  change unframe ((Turing.MultiTapeTM.frame pub ++ mail.word).take (S.receive.eval n)) = pub
  obtain ⟨k,hk⟩ := Nat.exists_eq_add_of_le fits
  rw [hk, List.take_length_add_append, unframe_frame_append]

section Packed

open PackedInstance PackedCodec HonestSimulation.Decision.Packed
attribute [local instance] Parameters.prime

variable (p : Parameters) {Q V Proof PC SC Pad : ℕ → Type}
variable [∀ i, Fintype (V i)] [∀ i, Nonempty (V i)] [∀ i, DecidableEq (Q i)]
variable (B : Backend p Q V Proof PC SC) (D : ProofDomains.Family p.Keys Q V Pad)
variable (proof : ∀ i, Format (Proof i)) (value : ∀ i, Format (V i))

abbrev codecPorts := PackedPorts.ports p B D proof value

@[expose] def packedSetup (n : ℕ) (input : Word) : Option (p.Matrix n) :=
  ((matrixFormat p n).checked).decode ((publicPart input).drop 2)

/-- Parse the actual native public setup, including when the environment
message has an arbitrarily long suffix after the complete setup prefix. -/
theorem packedSetup_read (S : Controller D.oracle) (n : ℕ)
    (C : Finset (Fin 2)) (matrix : p.Matrix n) (mail : Mail)
    (fits : (Turing.MultiTapeTM.frame
      ((instanceAt p B D (codecPorts p B D proof value)).publicWord n C matrix)).length ≤ S.receive.eval n) :
    packedSetup p n (S.read n (LocalUC.frame
      ((instanceAt p B D (codecPorts p B D proof value)).publicWord n C matrix) mail)) =
      some matrix := by
  unfold packedSetup
  rw [publicPart_read S _ mail fits]
  simp only [Instance.publicWord, List.drop_succ_cons, List.drop_zero, PackedInstance.instanceAt, PackedPorts.ports]
  exact ((matrixFormat p n).checked).decode_encode matrix


/-- The native role needs the whole canonical header and one short ideal
readiness acknowledgment. The bound is uniform over all legal setups,
states, mailbox traffic and corruption headers. -/
theorem packed_internal_frame_le (n : ℕ) (C : Finset (Fin 2)) (matrix : p.Matrix n)
    (view : Ideal.Readiness) :
    let I := instanceAt p B D (codecPorts p B D proof value)
    (LocalUC.frame (I.publicWord n C matrix) (.reply (true :: I.idealReply.encode view))).length ≤
      2 * challengeLength p n + 10 := by
  have readyLength : (PackedPorts.readiness.encode view).length ≤ 2 := by
    cases view <;> decide
  have matrixLen := matrixCode_within_challengeLength p n matrix
  unfold matrixFormat at matrixLen
  dsimp only
  simp only [LocalUC.frame, encPair_apply, encBits_apply, List.length_append, length_frame,
    Instance.publicWord, List.length_cons, Mail.word, PackedInstance.instanceAt, PackedPorts.ports,
    Format.checked]
  omega

/-- The actual encoded status command and its next native input roundtrip on
the canonical empty-corruption role. The proof includes padding, scheduler
decode, actual ideal state, and the native input cap. -/
theorem canonical_status_roundtrip (S : Controller D.oracle) (n : ℕ) (matrix : p.Matrix n)
    (room : 2 * challengeLength p n + 10 ≤ S.receive.eval n)
    (s : Cursor D.oracle n (Ideal.State (PackedRegev.Bits (p.message n)))) (extra : ℕ) :
    let I := instanceAt p B D (codecPorts p B D proof value)
    let req : Request D.oracle n := .action (.schedule (I.idealQuery.encode .status))
    let live := sideStep (I.ideal n ∅ matrix) s (SideAction.decode (req.word extra))
    live.endpoint = s.endpoint ∧ live.table = s.table ∧
      localMail (S.read n (LocalUC.frame (I.publicWord n ∅ matrix) live.mail)) =
        some (.reply (true :: I.idealReply.encode (Ideal.readiness s.endpoint))) := by
  let I := instanceAt p B D (codecPorts p B D proof value)
  dsimp only
  rw [← Request.cursor_after_word (I.ideal n ∅ matrix) s]
  simp only [Request.execute]
  dsimp only [I]
  rw [status_native (instanceAt p B D (codecPorts p B D proof value)) matrix s]
  exact ⟨rfl,rfl,localMail_word S _ _
    ((packed_internal_frame_le p B D proof value n ∅ matrix (Ideal.readiness s.endpoint)).trans room)⟩


end Packed
end EchoOT.HonestSimulation.Role
