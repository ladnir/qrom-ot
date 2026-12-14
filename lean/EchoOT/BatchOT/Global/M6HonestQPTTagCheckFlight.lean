import EchoOT.BatchOT.Global.M6HonestQPTChallengeWord

/-! Lower the receiver's complete confirmation after digest and challenge. -/

noncomputable section
set_option backward.isDefEq.respectTransparency false
namespace EchoOT.BatchOT.Global.M6HonestQPTTags

open Cslib Cslib.Quantum Cslib.Probability Cslib.Crypto.Protocols.UC.Quantum
open EchoOT.BatchOT EchoOT.BatchOTq M6NetworkPorts M6NetworkCodecs M6HonestQPTState ReceiverHonestProgram
open M6HonestQPTField M6HonestQPTReadWord M6HonestQPTRecord M6HonestQPTSparse M6HonestQPTOrder
open M6HonestQPTFrame (recvBit_exact recvKey_exact)
open Turing.MultiTapeTM

variable {F : ℕ → Params} {Sid : Type} [Session Sid]
  {D : ∀ k, Fields (F k)} {T : ∀ k, TapeFields (F k)}

private theorem labelsPacked_seed (sid : Sid) (R : ReadFields F sid) (A : Algebra F D) (B : Crypto F D T)
    (k : ℕ) (r : RecvCoins (F k)) (ρ : (F k).Seed) (seed packet : Word) (t : List Word) :
    labelsPacked sid R A B k (word (recvCoins (F k) (T k) (D k)) r) seed packet t =
      labelsPacked sid R A B k (word (recvCoins (F k) (T k) (D k)) {r with ρ := ρ}) seed packet t := by
  unfold labelsPacked
  congr 1
  apply List.map_congr_left
  intro j hj
  let i := (F k).rowEnum.symm ⟨j,List.mem_range.mp hj⟩
  have he : ((F k).rowEnum i).val = j := congrArg Fin.val (Equiv.apply_symm_apply _ _)
  rw [← he]
  simp only [labelRow,recvBit_exact,recvKey_exact]

def checkFlight (sid : Sid) (R : ReadFields F sid) (A : Algebra F D) (B : Crypto F D T)
    (I : CheckIndex F D) (fallbackSeed : ∀ k, (F k).Seed) (k : ℕ)
    (tape digest packet tags : Word) : FunctionOracleComp (DeviceOperation ⊕ Bool) Word := do
  let h ← bindingWord (F k) sid 1 packet
  let seed ← challengeWord (F k) sid 1 (fallbackSeed k) digest h
  staged sid 1 R k (initialCheck (F := F) sid k seed) (nextCheck sid R A B I k tape seed packet)
    (checkedFinish sid R A B I k tape seed packet tags)

theorem checkFlight_exact [∀ k, Nonempty (F k).Seed]
    (sid : Sid) (R : ReadFields F sid) (A : Algebra F D) (B : Crypto F D T)
    (I : CheckIndex F D) (fallbackSeed : ∀ k, (F k).Seed) (k limit : ℕ)
    (r : RecvCoins (F k)) (d : BitVec (F k).wb) (f4 : (F k).Flight4) :
    checkFlight sid R A B I fallbackSeed k (word (recvCoins (F k) (T k) (D k)) r)
      (VecWord (F k).wb d) (word (packetCode (F k)) f4.1) (word (tagVector (F k) (D k)) f4.2) =
      packCheck (F k) <$> ProbOracleComp.simulate (rawInterpret (F k) sid 1 limit)
        (M6HonestQPTSeed.check (fallbackSeed k) (R.fallback k) r d f4) := by
  unfold checkFlight M6HonestQPTSeed.check
  rw [bindingWord_exact sid 1 limit,bind_map_left,ProbOracleComp.simulate_bind,map_bind]
  apply bind_congr
  intro h
  rw [challengeWord_exact sid 1 limit,bind_map_left,ProbOracleComp.simulate_bind,map_bind]
  apply bind_congr
  intro y
  let ρ := (decode (F k).Seed y).getD (fallbackSeed k)
  let c : RecvCoins (F k) := {r with ρ := ρ}
  change staged sid 1 R k (initialCheck sid k (word (F k).seedCode c.ρ))
    (nextCheck sid R A B I k (word (recvCoins (F k) (T k) (D k)) r) (word (F k).seedCode c.ρ)
      (word (packetCode (F k)) f4.1))
    (checkedFinish sid R A B I k (word (recvCoins (F k) (T k) (D k)) r) (word (F k).seedCode c.ρ)
      (word (packetCode (F k)) f4.1) (word (tagVector (F k) (D k)) f4.2)) = _
  rw [initialCheck_exact sid k c]
  apply staged_exact
  · intro t
    unfold nextCheck
    rw [labelsPacked_seed sid R A B k r ρ]
    exact nextCheck_exact sid R A B I k c f4 t
  · intro t
    unfold checkedFinish
    rw [labelsPacked_seed sid R A B k r ρ]
    exact checkedFinish_exact sid R A B I k c h f4 t

end EchoOT.BatchOT.Global.M6HonestQPTTags
