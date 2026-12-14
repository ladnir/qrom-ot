import QromOT.Efficiency.Reduction.Codec.WarmStep

noncomputable section
set_option maxHeartbeats 3000000
set_option maxErrors 12
namespace QromOT.BatchOT.Global.CertifiedFixedCodec

open Cslib Cslib.Probability Cslib.Crypto.Protocols.UC Cslib.Crypto.Protocols.UC.Quantum
open QromOT.BatchOTq QromOT.BatchOTq.Passive CertifiedNetworkCodecs CertifiedNetworkPorts CertifiedPartyUniform
open QromOT.BatchOTq.Compact.PassiveReduction (Warm)
open HonestQPTField (Algebra)
open HonestQPTFrame

variable {P : Params}

def warmResultWord (D : Fields P) (r : NetR P × Warm P) : Word × Word :=
  (word (option (SimQPT.flight P D)) r.1,word (honestWarm P D) r.2)

theorem warmIdle_eq (D : Fields P) (s : Warm P) :
    warmIdle D (WarmWords.ofWarm D s) = warmResultWord D (none,s) := by
  rw [warmIdle,warmResultWord,WarmWords.pack_ofWarm]
  rw [word_option_none]

theorem warmSetSend_eq (D : Fields P) (s : Warm P) (phase : SPh) (f : Flight P) :
    warmSetSend (WarmWords.ofWarm D s) phase (warmFlightPack D (warmFlightTag f) (warmFlightPayload D f)) =
      warmResultWord D (some f,{s with sph := phase,sout := some f}) := by
  rw [warmFlightPack_exact]
  change (word _ (some f),(WarmWords.ofWarm D {s with sph := phase,sout := some f}).pack) = _
  rw [WarmWords.pack_ofWarm]
  rfl

theorem warmSetRecv_eq (D : Fields P) (s : Warm P) (phase : RPh P) (f : Flight P)
    (empty : warmRBody D phase = []) :
    warmSetRecv D (WarmWords.ofWarm D s) (warmRTag phase) (warmFlightPack D (warmFlightTag f) (warmFlightPayload D f)) =
      warmResultWord D (some f,{s with rph := phase,rout := some f}) := by
  rw [warmFlightPack_exact,warmSetRecv,← empty,warmRPhasePack_exact]
  change (word _ (some f),(WarmWords.ofWarm D {s with rph := phase,rout := some f}).pack) = _
  rw [WarmWords.pack_ofWarm]
  rfl

theorem warmCorrectionAt_exact (D : Fields P) (f : P.Flight5) :
    slice (word (option (SimQPT.flight P D)) (some (.f5 f))) (4 + D.outSeed.width) (choice P).width =
      word (choice P) f.2 := by
  rw [← warmFlightPack_exact D (.f5 f)]
  rw [warmFlightPack]
  let head := true :: tagWord (4 : Fin 6)
  let pre := head ++ word D.outSeed f.1
  let pad := List.replicate ((SimQPT.flight P D).width - 3 - (flight5 P D).width) false
  have hpre : pre.length = 4 + D.outSeed.width := by
    simp only [pre,List.length_append,word_length]; rfl
  have hf : true :: tag (tagWord (warmFlightTag (.f5 f))) (warmFlightPayload D (.f5 f))
        (SimQPT.flight P D).width = pre ++ word (choice P) f.2 ++ pad := by
    change true :: tag (tagWord (4 : Fin 6)) (word (flight5 P D) f) _ = _
    rw [show word (flight5 P D) f = word D.outSeed f.1 ++ word (choice P) f.2 from
      CertifiedPartyUniform.word_prod D.outSeed (choice P) f]
    simp only [tag,pre,head,pad,List.cons_append,List.append_assoc,← CertifiedPartyUniform.word_prod,word_length]
    rfl
  rw [hf,← hpre]
  simpa only [word_length] using slice_append pre (word (choice P) f.2) pad

variable {F : ℕ → Params} {D : ∀ k, Fields (F k)}

theorem warmSendWord_exact (A : Algebra F D) (k : ℕ) (s : Warm (F k))
    (m : Option (Flight (F k))) :
    warmSendWord A k (word (pairs (F k) (D k)) <$> ProbComp.uniform (F k).Pairs)
      (WarmWords.ofWarm (D k) s) (word (option (SimQPT.flight (F k) (D k))) m) =
    warmResultWord (D k) <$> (m.elim (pure (none,s)) (warmSend s)) := by
  have ps (t : Warm (F k)) : (WarmWords.ofWarm (D k) t).sPhase = word sPhase t.sph := rfl
  have pv (t : Warm (F k)) : (WarmWords.ofWarm (D k) t).view = word (SimQPT.view (F k) (D k)) t.view := rfl
  have pm (t : Warm (F k)) : (WarmWords.ofWarm (D k) t).msgs = word (option (pairs (F k) (D k))) t.msgs := rfl
  have pp (t : Warm (F k)) : (WarmWords.ofWarm (D k) t).pad = word (option (pairs (F k) (D k))) t.pad := rfl
  rw [warmSendWord,ps,pm]
  rcases s with ⟨v,c,p,σ,msg,rph,sph,rout,sout⟩
  cases sph <;> cases m
  all_goals try solve | simp [warmFlightHas_exact,warmIdle_eq]
  all_goals
    rename_i m
    cases m <;> simp [warmFlightHas_exact,warmFlightTag,(word sPhase).injective.eq_iff,
      warmSend,warmIdle_eq,pv,pp,warmViewDigest_exact,warmViewPkt_exact,warmViewTags_exact]
  case wait1.some.f1 K =>
    exact warmSetSend_eq (D k) _ .wait3 (.f2 v.h)
  case wait3.some.f3 ρ =>
    have h := warmSetSend_eq (D k)
      (⟨v,c,p,σ,msg,rph,.wait3,rout,sout⟩ : Warm (F k)) .wait5 (.f4 (v.L,v.tg))
    simpa only [warmFlightTag,warmFlightPayload,flight4,CertifiedPartyUniform.word_prod,HonestQPTTags.tagVector] using h
  case wait5.some.f5 f =>
    have hd (l : Word) : l.head?.getD false = l.headD false := by cases l <;> rfl
    rw [hd,isSomeWord]
    cases msg with
    | none => simp
    | some M =>
      simp only [Option.isSome_some,ite_true,warmDrawOpt_exact,
        Functor.map_map]
      apply congrArg (fun f => f <$> drawOpt p)
      funext pad
      rw [warmViewOutSalt_exact,show (word (option (pairs (F k) (D k))) (some M)).tail =
        word (pairs (F k) (D k)) M from by simpa using somePayload (pairs (F k) (D k)) M]
      rw [show slice (word (option (SimQPT.flight (F k) (D k))) (some (.f5 f)))
          (4 + (D k).outSeed.width) ((F k).n * zmod2Code.width) = word (choice (F k)) f.2
        from warmCorrectionAt_exact (D k) f,warmCipherWord_exact]
      rw [← senderOptionSome]
      let st : Warm (F k) := ⟨v,c,some pad,σ,some M,rph,.wait5,rout,sout⟩
      let Y : (F k).Flight6 := (v.ζ,fun j b => M j b + pad j (b + f.2 j))
      have h := warmSetSend_eq (D k) st .done (.f6 Y)
      simpa only [warmFlightTag,warmFlightPayload,flight6,CertifiedPartyUniform.word_prod,st,Y,WarmWords.ofWarm] using h

end QromOT.BatchOT.Global.CertifiedFixedCodec
