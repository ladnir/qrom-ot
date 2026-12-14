import EchoOT.BatchOT.Global.M6HonestQPTSenderTagPPT

/-! The complete sender response word including packed ciphertext and tag flights. -/

noncomputable section
set_option backward.isDefEq.respectTransparency false
namespace EchoOT.BatchOT.Global.M6HonestQPTSender

open Cslib Cslib.Quantum Cslib.Probability Cslib.Crypto.Protocols.UC.Quantum
open EchoOT.BatchOT EchoOT.BatchOTq M6NetworkPorts M6NetworkCodecs M6HonestQPTState ReceiverHonestProgram
open M6HonestQPTField M6HonestQPTAddrWord M6HonestQPTReadWord M6HonestQPTTags
open M6HonestQPTFirst (LocalWidths)
open M6HonestQPTFrame (FieldWidths FieldValidity)
open Turing.MultiTapeTM ComputableInPolyTime

variable {F : ℕ → Params} {Sid : Type} [Session Sid]
  {D : ∀ k, Fields (F k)} {T : ∀ k, TapeFields (F k)}

def firstWord (P : Params) (sid : Sid) (i : Fin 2) (keys : Word) :
    FunctionOracleComp (DeviceOperation ⊕ Bool) Word :=
  packedRead sid i (GlobalLayout.addressBits P Sid) (GlobalLayout.answerBits P) P.wb
    (place sid .first (GlobalLayout.addressBits P Sid) keys)

theorem firstWord_exact {P : Params} (sid : Sid) (i : Fin 2) (limit : ℕ) (keys : P.Flight1) :
    firstWord P sid i (word (flight1Code P) keys) =
      VecWord P.wb <$> ProbOracleComp.simulate (rawInterpret P sid i limit) (first keys) := by
  unfold firstWord
  have h := place_exact sid .first (code P.Flight1 keys)
  change place sid .first (GlobalLayout.addressBits P Sid) (word (flight1Code P) keys) = _ at h
  rw [h]
  have hr := packedRead_exact sid i HashPort.first (code P.Flight1 keys) limit
  change _ = packedRead sid i (GlobalLayout.addressBits P Sid) (GlobalLayout.answerBits P) P.wb _ at hr
  rw [← hr]
  simp only [first,bind_pure_comp,ReceiverHonestProgram.get,ProbOracleComp.simulate_map,
    ProbOracleComp.simulate_query,Functor.map_map]
  congr 1
  funext v
  change List.ofFn v = List.ofFn (bitVecEquiv P.wb ((bitVecEquiv P.wb).symm v))
  rw [Equiv.apply_symm_apply]

def response (sid : Sid) (R : ReadFields F sid) (A : Algebra F D) (B : Crypto F D T) (O : OddWord F T)
    (I : CheckIndex F D) (fallbackSeed : ∀ k, (F k).Seed) (k : ℕ) (tape keys : Word) :
    FunctionOracleComp (DeviceOperation ⊕ Bool) Word := do
  let pkt ← packetPhase sid R A B O k tape keys
  let digest ← bindingWord (F k) sid 0 pkt
  let d ← firstWord (F k) sid 0 keys
  let ρ ← challengeWord (F k) sid 0 (fallbackSeed k) d digest
  (fun tags => pkt ++ tags) <$> tagPhase sid R A B O I k tape ρ

theorem response_exact (sid : Sid) (R : ReadFields F sid) (A : Algebra F D) (B : Crypto F D T)
    (O : OddWord F T) (I : CheckIndex F D) (sf : ∀ k, (F k).Seed) (k limit : ℕ)
    (c : SendCoins (F k)) (K : (F k).Flight1) :
    response sid R A B O I sf k (word (sendCoins (F k) (T k)) c) (word (flight1Code (F k)) K) =
      word ((flight4 (F k) (D k)).prod (F k).labCode) <$>
        ProbOracleComp.simulate (rawInterpret (F k) sid 0 limit) (M6HonestQPTSeed.response (sf k) (R.fallback k) c K) := by
  unfold response M6HonestQPTSeed.response
  rw [packetPhase_exact sid R A B O k limit,bind_map_left,ProbOracleComp.simulate_bind,map_bind]
  apply bind_congr
  intro pkt
  rw [bindingWord_exact sid 0 limit,bind_map_left,ProbOracleComp.simulate_bind,map_bind]
  apply bind_congr
  intro h
  rw [firstWord_exact sid 0 limit,bind_map_left,ProbOracleComp.simulate_bind,map_bind]
  apply bind_congr
  intro d
  rw [challengeWord_exact sid 0 limit,bind_map_left,ProbOracleComp.simulate_bind,map_bind]
  apply bind_congr
  intro y
  dsimp only
  rw [tagPhase_exact sid R A B O I k limit]
  simp only [bind_pure_comp,ProbOracleComp.simulate_map,Functor.map_map]
  congr 1
  funext x
  simp only [M6PartyUniform.word_prod]
  unfold flight4
  rw [M6PartyUniform.word_prod]
  change _ = (_ ++ word (tagVector (F k) (D k)) x.1) ++ _
  rw [List.append_assoc]

theorem response_lift (sid : Sid) (R : ReadFields F sid) (A : Algebra F D) (B : Crypto F D T)
    (O : OddWord F T) (I : CheckIndex F D) (sf : ∀ k, (F k).Seed)
    (w : FieldWidths F D T) (v : FieldValidity F D T) (wa : LocalWidths F)
    (hf : ComputableInPolyTime (fun k => word (F k).seedCode (sf k)) encUnary encBits)
    {α : Type} {input : α ↪ Word} {k : α → ℕ} {tape keys : α → Word}
    (hk : ComputableInPolyTime k input encUnary) (ht : ComputableInPolyTime tape input encBits)
    (hx : ComputableInPolyTime keys input encBits) :
    IsOraclePPTOn input encBits (fun a => response sid R A B O I sf (k a) (tape a) (keys a)) := by
  let e1 := encProd input encBits
  let e2 := encProd e1 encBits
  let e3 := encProd e2 encBits
  let e4 := encProd e3 encBits
  let p1 := ComputableInPolyTime.fst input encBits
  let p2 := ComputableInPolyTime.fst e1 encBits
  let p3 := ComputableInPolyTime.fst e2 encBits
  let p4 := ComputableInPolyTime.fst e3 encBits
  let hp1 := hk.comp p1
  let hp2 := hp1.comp p2
  let hp3 := hp2.comp p3
  let hp4 := hp3.comp p4
  let hpack := packetPhase_lift sid R A B O w wa hk ht hx
  let hbind := bindingWord_lift sid 0 R w hp1 (ComputableInPolyTime.snd input encBits)
  have hfirst : IsOraclePPTOn e2 encBits (fun a : (α × Word) × Word =>
      firstWord (F (k a.1.1)) sid 0 (keys a.1.1)) :=
    packedRead_lift sid 0 (R.addressWidth.comp hp2) (R.answerWidth.comp hp2) (w.digest.comp hp2)
      (place_lift sid .first (R.addressWidth.comp hp2) (hx.comp (p1.comp p2)))
  let hchallenge := challengeWord_lift sid 0 R w v sf hf hp3 (ComputableInPolyTime.snd e2 encBits)
    ((ComputableInPolyTime.snd e1 encBits).comp p3)
  let htag := tagPhase_lift sid R A B O I w wa hp4 (ht.comp (p1.comp (p2.comp (p3.comp p4))))
    (ComputableInPolyTime.snd e3 encBits)
  have hres : ComputableInPolyTime (fun a : ((((α × Word) × Word) × Word) × Word) × Word => a.1.1.1.1.2 ++ a.2)
      (encProd e4 encBits) encBits :=
    bitsAppend ((ComputableInPolyTime.snd input encBits).comp
      (p2.comp (p3.comp (p4.comp (ComputableInPolyTime.fst e4 encBits))))) (ComputableInPolyTime.snd _ _)
  exact hpack.bind_with (hbind.bind_with (hfirst.bind_with (hchallenge.bind_with
    (htag.map_with (f := fun a y => a.1.1.1.2 ++ y) hres))))

end EchoOT.BatchOT.Global.M6HonestQPTSender
