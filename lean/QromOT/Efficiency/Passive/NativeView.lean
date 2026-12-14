import QromOT.Efficiency.Passive.Ports
/-! # Packing the fresh view with the actual sequence of reads -/

noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1800000
namespace QromOT.BatchOT.Global.PassiveQPT

open Cslib Cslib.Quantum Cslib.Probability Cslib.Crypto.Protocols.UC Cslib.Crypto.Protocols.UC.Quantum
open QromOT.BatchOT QromOT.BatchOTq Compact SessionRouting ReceiverPhysicalTrigger
open PassiveQPTAdvance SimQPTExplicit SimQPT CertifiedNetworkPorts CertifiedNetworkCodecs
open CertifiedSimLower BasisGates ReceiverHonestProgram
open Turing.MultiTapeTM ComputableInPolyTime
open HonestQPTReadWord HonestQPTRecord HonestQPTFrame

variable {Sid : Type} [Session Sid] {F : ℕ → Params} (D : ∀ k, Fields (F k)) (sid : Sid)
  {AQ AR : ℕ → Type} {LA : (k : ℕ) → ℕ → AQ k → Type}
  (external : Computational.Presentation (fun k => LA k k) (fun k => netSpec (AQ k) (AR k)))

open HonestQPTState HonestQPTField HonestQPTSender CertifiedPartyUniform HonestQPTSparse
open HonestQPTTags (CheckIndex)
open QromOT.BatchOTq.Passive Receiver.Rows

variable {T : ∀ k, TapeFields (F k)}
  {H : ∀ k, RowHiding (F k)} {tl : ∀ k, BitCode (H k).Tail}
  (R : ReadFields F sid) (A : Algebra F D) (B : Crypto F D T)
  (M : MaskTails H tl) (I : CheckIndex F D) (d : ∀ k, Defaults (F k))

def nativeView (k : ℕ) (keys out tape tails tags : List Bool) :
    FunctionOracleComp (DeviceOperation ⊕ (imported D sid external).Channel) (List Bool) := do
  let packet ← tailPhase (fetchMain D sid external) sid R A B M k tape keys tails
  let h ← digestRead D sid external k .bind packet
  let f ← digestRead D sid external k .first keys
  let seed ← seedRead D sid external k (d k).seed f h
  let tg ← tagsPhase (fetchMain D sid external) sid R A B I k (tapeSalt (T k) tape) seed tags
  return keys ++ (packet ++ (h ++ (seed ++ (tg ++ (out ++ tapeOutSalt (T k) tape)))))

theorem nativeView_exact (k : ℕ) (pos : WirePos (ReceiverRuntime.W (F k) Sid)) (cap : ℕ)
    (hp : ∀ j : ReceiverRuntime.Reg (F k) Sid, pos (.inl j) = j.val)
    (hd : R.fallback k = (d k).table) (c : PassiveCoins (H k)) :
    nativeView D sid external R A B M I d k
      (word (flight1Code (F k)) (firstFlight c.n)) (word (D k).outSeed c.ab)
      (word (sendCoins (F k) (T k)) c.sc) (word (rows (F k) (both (tl k))) c.tl)
      (word (checks (F k) (D k) (both zmod2Code)) c.W) =
    word (view (F k) (D k)) <$> lowerAt D sid external k pos cap
      (ProbOracleComp.simulate PassiveRuntime.viewAction (passiveView (d k) (H k) c)) := by
  have he := fetchMain_exact D sid external k pos cap hp
  let p := interp D sid external k pos cap
  have ht := tailPhase_exact (fetchMain D sid external) sid R A B M k p he c.sc c.tl (firstFlight c.n)
  rw [hd] at ht
  rw [lower_view,nativeView,ht,bind_map_left]
  simp only [passiveView,ProbOracleComp.simulate_bind,ProbOracleComp.simulate_pure,
    map_bind, map_pure]
  apply bind_congr
  intro packet
  rw [bindRead_exact D sid external k pos cap hp,bind_map_left]
  apply bind_congr
  intro h
  rw [firstRead_exact D sid external k pos cap hp,bind_map_left]
  apply bind_congr
  intro f
  rw [seedRead_exact D sid external k pos cap hp,bind_map_left]
  apply bind_congr
  intro y
  have hg := tagsPhase_exact (fetchMain D sid external) sid R A B I k p he c.sc.η
    ((decode (F k).Seed y).getD (d k).seed) c.W
  rw [hd] at hg
  rw [tapeSalt_exact,tapeOutSalt_exact,hg,bind_map_left]
  apply bind_congr
  intro tags
  simp only [view,CertifiedFixedCodec.word_transfer,Equiv.coe_fn_mk,CertifiedPartyUniform.word_prod]

end QromOT.BatchOT.Global.PassiveQPT
