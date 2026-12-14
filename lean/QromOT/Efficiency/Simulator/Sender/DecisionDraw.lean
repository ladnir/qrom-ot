import QromOT.Efficiency.Simulator.Sender.DecisionPrep
import QromOT.Efficiency.Simulator.Sender.DecisionResult
import QromOT.Efficiency.Simulator.Sender.DecisionPorts

/-! The sender word decision reads the two adaptive batches and draws a correction on acceptance. -/
noncomputable section
namespace QromOT.BatchOT.Global.SimQPTExplicit
open Cslib Cslib.Quantum Cslib.Probability Cslib.Crypto.Protocols.UC Cslib.Crypto.Protocols.UC.Quantum
open QromOT.BatchOTq Compact BasisGates CertifiedNetworkCodecs CertifiedNetworkPorts HonestQPTState SimQPT
open HonestQPTField (Algebra Crypto Word)
open HonestQPTTags (CheckIndex packetSalt formatOK)
open HonestQPTReadWord
open Turing.MultiTapeTM DepWordInterface

variable {Sid : Type} [Session Sid] {F : ℕ → Params} (D : ∀ k, Fields (F k)) (sid : Sid)
  {AQ AR : ℕ → Type} {LA : (k : ℕ) → ℕ → AQ k → Type}
  (external : Computational.Presentation (fun k => LA k k) (fun k => netSpec (AQ k) (AR k)))
  {T : ∀ k, TapeFields (F k)}

def senderDrawDecisionWord (R : ReadFields F sid) (A : Algebra F D) (B : Crypto F D T)
    (I : CheckIndex F D) (k : ℕ) (keys b seed packet tags ab : Word) := do
  let t ← senderReadBatch sid R (PassiveQPT.fetchMain D sid external) k (decisionHeadAddrs (F := F) sid k seed) []
  let pre := decisionPrep sid R A B I k keys b seed packet t
  let salt := packetSalt (F k) packet
  let u ← senderReadBatch sid R (PassiveQPT.fetchMain D sid external) k
    (decisionRoundTwo sid A I k salt seed pre.2.1 pre.2.2) t
  if formatOK B k packet && decisionPasses sid R A B I k salt seed tags pre.2.2 u then
    let corr ← ProbOracleComp.sample (word (choice (F k)) <$> ProbComp.uniform (F k).Choice)
    let delta := (classSelect sid R A B I k salt seed tags pre.2.1 pre.2.2 u).getD (A.zero k)
    pure (senderDrawFinish ab corr delta (decisionOut A B k ab pre.1))
  else pure (List.replicate (senderDrawCode (F k) (D k)).width false)

def senderDrawWord (R : ReadFields F sid) (A : Algebra F D) (B : Crypto F D T)
    (I : CheckIndex F D) (default : ∀ k, (F k).Seed) (k _cap : ℕ) (digest keys flight : Word)
    [Nonempty (F k).OutSeed] := do
  let ab ← ProbOracleComp.sample (word (D k).outSeed <$> ProbComp.uniform (F k).OutSeed)
  let b ← ProbOracleComp.sample (word (rows (F k) zmod2Code) <$> ProbComp.uniform ((F k).Row → ZMod 2))
  let packet := flight.take (packetCode (F k)).width
  let tags := flight.drop (packetCode (F k)).width
  let h ← PassiveQPT.digestRead D sid external k .bind packet
  let ρ ← PassiveQPT.seedRead D sid external k (default k) digest h
  senderDrawDecisionWord D sid external R A B I k keys b ρ packet tags ab

end QromOT.BatchOT.Global.SimQPTExplicit
