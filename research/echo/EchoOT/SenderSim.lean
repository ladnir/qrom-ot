module

public import EchoOT.Real
public import EchoOT.Ideal

/-!
# Simulating a corrupt sender after programming the two public keys

The simulator knows both secret keys. A valid common-plaintext witness
forces both decryptions to give the same reply for every choice of
encryption coins. After seeing that reply the sender may abort or send
arbitrary well-shaped payload ciphertexts. These decryptions supply the
ideal sender input even when the ciphertexts have no encryption witness.
-/

public section

namespace EchoOT.SenderSim

variable {K : Type} [AddCommGroup K] (P : Real.Primitives K)

/-- A true confirmation statement for these exact public keys and ciphertexts. -/
def commonOpening (p : Real.Branches K) (c : Real.Branches P.ChallengeCipher) : Prop :=
  ∃ r : P.Challenge, ∃ coins : Real.Branches P.ChallengeCoins,
    ∀ b, c b = P.encC (p b) r (coins b)

theorem echo_agrees (correct : Real.Correct P) (p : Real.Branches K)
    (c : Real.Branches P.ChallengeCipher) (sk : Real.Branches P.Secret)
    (normal : ∀ b, ∃ e, p b = P.normalKey (sk b) e) (opening : commonOpening P p c)
    (b : Bool) : P.decC (sk false) (c false) = P.decC (sk b) (c b) := by
  obtain ⟨r, coins, h⟩ := opening
  have dec (i : Bool) : P.decC (sk i) (c i) = r := by
    obtain ⟨e, he⟩ := normal i
    rw [h i, he, correct.decryptChallenge]
  exact (dec false).trans (dec b).symm

/-- The simulator submits the two total decryptions or signals a sender abort.
The receiver already registered its private choice. -/
def deliver (sk : Real.Branches P.Secret) (b : Bool)
    (packet : Option (Real.Branches P.MessageCipher)) : Option (Ideal.Output P.Message) :=
  let s := (Ideal.inputStep 1 (.choose b) (Ideal.initial P.Message {0})).2
  let command : Ideal.Input P.Message := match packet with
    | none => .abort
    | some t => .offer (P.decM (sk false) (t false)) (P.decM (sk true) (t true))
  let s := (Ideal.inputStep 0 command s).2
  (Ideal.inputStep 1 .poll (Ideal.scheduleStep .release s).2).1

/-- The sender's last packet can depend on the echo. For every such
continuation the ideal receiver obtains the same result as decrypting its
own branch or observing the sender's abort. -/
theorem adaptive_last_packet (correct : Real.Correct P) (p : Real.Branches K)
    (c : Real.Branches P.ChallengeCipher) (sk : Real.Branches P.Secret)
    (normal : ∀ b, ∃ e, p b = P.normalKey (sk b) e) (opening : commonOpening P p c)
    (b : Bool) (reply : P.Challenge → Option (Real.Branches P.MessageCipher)) :
    deliver P sk b (reply (P.decC (sk false) (c false))) =
      some (match reply (P.decC (sk b) (c b)) with
        | none => .aborted
        | some t => .received (P.decM (sk b) (t b))) := by
  rw [echo_agrees P correct p c sk normal opening b]
  cases reply (P.decC (sk b) (c b)) <;> cases b <;> rfl

end EchoOT.SenderSim
