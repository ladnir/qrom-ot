import QromOT.Efficiency.Simulator.Sender.DecisionCoreRun

namespace QromOT.BatchOT.Global.SimQPTExplicit
open Cslib Cslib.Quantum Cslib.Probability Cslib.Crypto.Protocols.UC Cslib.Crypto.Protocols.UC.Quantum
open QromOT.BatchOT QromOT.BatchOTq Compact CorruptSender BasisGates
open CertifiedNetworkCodecs CertifiedNetworkPorts HonestQPTState HonestQPTField HonestQPTTags
open HonestQPTReadWord
open SimQPT
open Turing.MultiTapeTM DepWordInterface

variable {Sid : Type} [Session Sid] {F : ℕ → Params} (D : ∀ k, Fields (F k)) (sid : Sid)
  {AQ AR : ℕ → Type} {LA : (k : ℕ) → ℕ → AQ k → Type}
  (external : Computational.Presentation (fun k => LA k k) (fun k => netSpec (AQ k) (AR k)))
  {T : ∀ k, TapeFields (F k)}

set_option backward.isDefEq.respectTransparency false in
theorem senderDrawWord_exact (R : ReadFields F sid) (A : Algebra F D) (B : Crypto F D T)
    (I : CheckIndex F D) (default : ∀ k, (F k).Seed) (k : ℕ) [Nonempty (F k).OutSeed]
    (pos : WirePos (ReceiverRuntime.W (F k) Sid)) (cap : ℕ)
    (hp : ∀ j : ReceiverRuntime.Reg (F k) Sid, pos (.inl j) = j.val)
    (d : Defaults (F k)) (hd : d.table = R.fallback k) (hseed : d.seed = default k)
    (cfg : SimConfig (F k))
    (hr : cfg.rows = (List.finRange (Fintype.card (F k).Row)).map (F k).rowEnum.symm) (hs : cfg.solve.Correct)
    (digest : BitVec (F k).wb) (ks : (F k).Row × ZMod 2 → (F k).KeyCoins) (f : (F k).Flight4) :
    senderDrawWord D sid external R A B I default k cap (word (digestCode (F k)) digest)
      (word (keyTape (F k) (T k)) ks) (word (flight4 (F k) (D k)) f) =
    word (senderDrawCode (F k) (D k)) <$>
      lowerSender sid ((imported D sid external).atParam k) (importedLend D sid external k) pos cap
        (senderDraw d sid cfg digest (Function.curry ks) f) := by
  rw [senderDrawWord]
  have hsource : senderDraw d sid cfg digest (Function.curry ks) f = (do
    let ab ← ProbOracleComp.sample (ProbComp.uniform (F k).OutSeed)
    let b ← ProbOracleComp.sample (ProbComp.uniform ((F k).Row → ZMod 2))
    let h ← SenderRuntime.readBind sid f.1
    let ρ ← senderSeed d sid (digest,h)
    senderDecisionBody d sid cfg ρ ks f b ab) := rfl
  rw [hsource]
  simp only [lowerSender_bind,lowerSender_sample,ProbOracleComp.sample_map,bind_map_left,map_bind]
  apply bind_congr
  intro ab
  apply bind_congr
  intro b
  have hpkt : (word (flight4 (F k) (D k)) f).take (packetCode (F k)).width = word (packetCode (F k)) f.1 := by
    rw [flight4,CertifiedPartyUniform.word_prod,← CertifiedPartyUniform.length_word (packetCode (F k)) f.1,List.take_left]
  have htags : (word (flight4 (F k) (D k)) f).drop (packetCode (F k)).width = word (tagVector (F k) (D k)) f.2 := by
    rw [flight4,CertifiedPartyUniform.word_prod,← CertifiedPartyUniform.length_word (packetCode (F k)) f.1,List.drop_left]
    rfl
  rw [hpkt,htags,sender_bind_exact D sid external k pos cap hp,bind_map_left]
  apply bind_congr
  intro h
  rw [← hseed,sender_seed_exact D sid external k pos cap hp,bind_map_left]
  apply bind_congr
  intro ρ
  exact senderDrawDecisionWord_exact D sid external R A B I k pos cap hp d hd cfg hr hs ρ ks f b ab

end QromOT.BatchOT.Global.SimQPTExplicit
