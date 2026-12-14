import EchoOT.BatchOT.Global.M6SimQPTSenderDecisionRoundExact
import EchoOT.BatchOT.Global.M6SimQPTSenderDecisionSearchExact
import EchoOT.BatchOT.Global.M6SimQPTSenderDecisionDraw
import EchoOT.BatchOT.Global.M6SimQPTSenderDecisionHeaderStable
import EchoOT.BatchOT.Global.M6SimQPTSenderDecisionPrepExact
import EchoOT.BatchOT.Global.M6SimQPTSenderDecisionPassesExact

noncomputable section
set_option maxHeartbeats 3500000
set_option backward.isDefEq.respectTransparency false
namespace EchoOT.BatchOT.Global.M6SimQPTExplicit
open Cslib Cslib.Quantum Cslib.Probability Cslib.Crypto.Protocols.UC Cslib.Crypto.Protocols.UC.Quantum
open EchoOT.BatchOT EchoOT.BatchOTq Compact CorruptSender BasisGates
open M6NetworkCodecs M6NetworkPorts M6HonestQPTState M6HonestQPTField M6HonestQPTTags
open M6HonestQPTReadWord M6HonestQPTRecord M6HonestQPTSparse
open M6SimQPT (keyTape readTape SimImport SimQuery SimLending imported importedLend)
open Turing.MultiTapeTM DepWordInterface

variable {Sid : Type} [Session Sid] {F : ℕ → Params} (D : ∀ k, Fields (F k)) (sid : Sid)
  {AQ AR : ℕ → Type} {LA : (k : ℕ) → ℕ → AQ k → Type}
  (external : Computational.Presentation (fun k => LA k k) (fun k => netSpec (AQ k) (AR k)))
  {T : ∀ k, TapeFields (F k)}

theorem lowerSender_sample {P : Params} {Y : Type} (w : WordInterface (SimImport P Sid))
    {card : SimQuery P Sid → ℕ} (lend : ∀ j, SimLending P Sid j ≃ Fin (card j))
    (pos : WirePos (ReceiverRuntime.W P Sid)) (limit : ℕ) (x : ProbComp Y) :
    lowerSender sid w lend pos limit (ProbOracleComp.sample x) = ProbOracleComp.sample x := by
  simp only [lowerSender,ProbOracleComp.simulate_sample,qLowerWith_sample]

def senderDecisionBody (d : Defaults P) (sid : Sid) (cfg : SimConfig P) (ρ : P.Seed)
    (ks : P.Row × ZMod 2 → P.KeyCoins) (f : P.Flight4) (b : P.Row → ZMod 2) (ab : P.OutSeed) :
    SenderRuntime.Runtime P Sid (FS.SenderReads.Result P) := do
  let t ← readTape (senderMain d sid) (readOrder (decisionHeader ρ)) []
  let u ← readTape (senderMain d sid)
    (readOrder (decisionTags ((table d.table t).viewAt f.1.1 ρ) ρ (Function.curry ks) f b)) t
  let v := decisionData cfg ((table d.table u).viewAt f.1.1 ρ) (Function.curry ks) f b ab
  if formatsOk f.1 && v.1 then
    let c ← ProbOracleComp.sample (ProbComp.uniform P.Choice)
    return some (ab,⟨c,v.2.1.getD 0,v.2.2⟩)
  else return none

theorem senderDrawDecisionWord_exact (R : ReadFields F sid) (A : Algebra F D) (B : Crypto F D T)
    (I : CheckIndex F D) (k : ℕ) (pos : WirePos (ReceiverRuntime.W (F k) Sid)) (cap : ℕ)
    (hp : ∀ j : ReceiverRuntime.Reg (F k) Sid, pos (.inl j) = j.val)
    (d : Defaults (F k)) (hd : d.table = R.fallback k)
    (cfg : SimConfig (F k))
    (hr : cfg.rows = (List.finRange (Fintype.card (F k).Row)).map (F k).rowEnum.symm) (hs : cfg.solve.Correct)
    (ρ : (F k).Seed) (ks : (F k).Row × ZMod 2 → (F k).KeyCoins) (f : (F k).Flight4)
    (b : (F k).Row → ZMod 2) (ab : (F k).OutSeed) :
    senderDrawDecisionWord D sid external R A B I k (word (keyTape (F k) (T k)) ks)
      (word (rows (F k) zmod2Code) b) (word (F k).seedCode ρ) (word (packetCode (F k)) f.1)
      (word (tagVector (F k) (D k)) f.2) (word (D k).outSeed ab) =
      word (senderDrawCode (F k) (D k)) <$>
        lowerSender sid ((imported D sid external).atParam k) (importedLend D sid external k)
          pos cap (senderDecisionBody d sid cfg ρ ks f b ab) := by
  rw [senderDrawDecisionWord,decisionHeadAddrs_exact,← List.map_nil (f := entry sid)]
  rw [senderReadBatch_exact sid R _ k _ [] _ (sender_fetchMain_exact D sid external k pos cap hp),bind_map_left]
  simp only [senderDecisionBody,lowerSender_bind,lowerSender_readTape,lowerSender_main,hd,map_bind]
  apply bind_congr
  intro t
  simp only [decisionPrep_exact,packetSalt_exact]
  rw [decisionRoundTwo_exact,senderReadBatch_exact sid R _ k _ t _ (sender_fetchMain_exact D sid external k pos cap hp),bind_map_left]
  apply senderReadTape_congr (R.fallback k)
  intro u hu
  let V₀ := (table (R.fallback k) t).viewAt f.1.1 ρ
  let V₁ := (table (R.fallback k) u).viewAt f.1.1 ρ
  have hsame : ∀ a : (F k).Addr, a.1 ≠ .bit → table (R.fallback k) u a = table (R.fallback k) t a :=
    fun a h => hu a (fun hm => h (decisionTags_domain V₀ ρ (Function.curry ks) f b hm))
  obtain ⟨hS,hC,hT⟩ := decisionView_header f.1.1 ρ hsame
  obtain ⟨hL,hD⟩ := decisionLabels_header hS hT (Function.curry ks) f.1 b
  change V₁.checkVal = V₀.checkVal at hC
  change labelsAt V₁ (Function.curry ks) f.1 b = labelsAt V₀ (Function.curry ks) f.1 b at hL
  change diff V₁ (Function.curry ks) f.1 = diff V₀ (Function.curry ks) f.1 at hD
  rw [← hC,← hL,← hD]
  rw [decisionPasses_exact,formatOK_exact]
  change (if formatsOk f.1 && passes V₁ (Function.curry ks) f b then _ else _) = _
  rw [decisionData]
  split
  · simp only [lowerSender_bind,lowerSender_pure,lowerSender_sample,ProbOracleComp.sample_map,map_bind,map_pure,bind_map_left]
    apply bind_congr
    intro c
    rw [classSelect_exact sid R A B I k cfg hr hs,decisionOut_exact]
    have hout : outLabel V₁ (Function.curry ks) f b ab =
        fun j => mix ((F k).outRow ab j) (labelsAt V₁ (Function.curry ks) f.1 b) := rfl
    rw [← hout]
    cases findClass cfg V₁ (Function.curry ks) f b <;>
      congr 1 <;>
      simpa only [Option.map_none, Option.map_some, Option.getD_none, Option.getD_some, A.zero_exact] using
        (senderDrawFinish_exact (F k) (D k) ab ⟨c, _, outLabel V₁ (Function.curry ks) f b ab⟩)
  · simp only [lowerSender_pure,map_pure]
    congr 1
    exact (M6FixedCodec.word_option_none _).symm

end EchoOT.BatchOT.Global.M6SimQPTExplicit
