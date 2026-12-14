import QromOT.Efficiency.Reduction.Codec.WarmSendExact

noncomputable section
set_option maxHeartbeats 5000000
set_option maxErrors 8
namespace QromOT.BatchOT.Global.CertifiedFixedCodec
open Cslib Cslib.Probability Cslib.Crypto.Protocols.UC Cslib.Crypto.Protocols.UC.Quantum
open QromOT.BatchOTq QromOT.BatchOTq.Passive CertifiedNetworkCodecs CertifiedNetworkPorts CertifiedPartyUniform
open QromOT.BatchOTq.Compact.PassiveReduction (Warm)
open HonestQPTFrame
open HonestQPTField (Algebra)

variable {P : Params}

theorem warmRecvWord_exact (D : Fields P) (s : Warm P) (m : Option (Flight P)) :
    warmRecvWord D (word (choice P) <$> ProbComp.uniform P.Choice) (WarmWords.ofWarm D s)
      (word (option (SimQPT.flight P D)) m) =
    warmResultWord D <$> (m.elim (pure (none,s)) (warmRecv s)) := by
  have pv (t : Warm P) : (WarmWords.ofWarm D t).view = word (SimQPT.view P D) t.view := rfl
  have pc (t : Warm P) : (WarmWords.ofWarm D t).choice = word (option (choice P)) t.σ := rfl
  have pm (t : Warm P) : (WarmWords.ofWarm D t).msgs = word (option (pairs P D)) t.msgs := rfl
  have co (t : Warm P) : (WarmWords.ofWarm D t).corr = word (option (choice P)) t.corr := rfl
  have inj : Function.Injective (tagWord (t := 6)) := by decide
  have phase : (WarmWords.ofWarm D s).rPhase.take 3 = tagWord (warmRTag s.rph) :=
    warmRPhaseTag D s.rph
  rw [warmRecvWord,phase]
  rcases s with ⟨v,c,p,σ,msg,rph,sph,rout,sout⟩
  cases rph <;> cases m
  all_goals try solve | simp [warmFlightHas_exact,warmIdle_eq]
  all_goals
    rename_i m
    cases m <;> simp [warmFlightHas_exact,warmFlightTag,inj.eq_iff,warmRTag,warmRecv,warmIdle_eq,
      pv,pc,pm,co,warmViewSeed_exact]
  case wait2.some.f2 h =>
    exact warmSetRecv_eq D _ .wait4 (.f3 v.ρ) rfl
  case wait4.some.f4 f =>
    have hd (l : Word) : l.head?.getD false = l.headD false := by cases l <;> rfl
    rw [hd,isSomeWord]
    cases σ with
    | none => simp
    | some b =>
      simp only [Option.isSome_some,ite_true,warmDrawOpt_exact,Functor.map_map]
      apply congrArg (fun f => f <$> drawOpt c)
      funext corr
      rw [warmViewOutSeed_exact,show (word (option (choice P)) (some b)).tail = word (choice P) b
        from by simpa using somePayload (choice P) b]
      rw [warmXorWord_exact,← senderOptionSome]
      let st : Warm P := ⟨v,some corr,p,some b,msg,.wait4,sph,rout,sout⟩
      let Y : P.Flight5 := (v.ab,fun j => b j + corr j)
      have h := warmSetRecv_eq D st .wait6 (.f5 Y) rfl
      simpa only [warmRTag,warmFlightTag,warmFlightPayload,flight5,CertifiedPartyUniform.word_prod,
        st,Y,WarmWords.ofWarm] using h
  case wait6.some.f6 f =>
    have hd (l : Word) : l.head?.getD false = l.headD false := by cases l <;> rfl
    simp only [hd,isSomeWord]
    cases σ with
    | none => simp
    | some b =>
      cases msg with
      | none => simp
      | some m =>
        simp only [Option.isSome_some,ite_true,true_and]
        rw [show (word (option (choice P)) (some b)).tail = word (choice P) b
          from by simpa using somePayload (choice P) b]
        rw [show (word (option (pairs P D)) (some m)).tail = word (pairs P D) m
          from by simpa using somePayload (pairs P D) m,warmSelectWord_exact]
        rw [show warmRPhasePack D 4 (word (output P D) (select m b)) =
          word (rPhase P D) (.done (select m b)) from warmRPhasePack_exact D (.done (select m b))]
        let st : Warm P := ⟨v,c,p,some b,some m,.done (select m b),sph,rout,sout⟩
        rw [map_pure]
        change pure (word (option (SimQPT.flight P D)) none,(WarmWords.ofWarm D st).pack) = _
        rw [WarmWords.pack_ofWarm]
        rfl

variable {F : ℕ → Params} {D : ∀ k, Fields (F k)}

theorem warmDeliverWord_exact (A : Algebra F D) (k : ℕ) (i : Fin 2)
    (s : Warm (F k)) :
    warmDeliverWord A k (word (pairs (F k) (D k)) <$> ProbComp.uniform (F k).Pairs)
      (word (choice (F k)) <$> ProbComp.uniform (F k).Choice)
      (decide (i = 0)) (word (honestWarm (F k) (D k)) s) =
    warmResultWord (D k) <$> warmNet (.deliver i) s := by
  rw [warmDeliverWord,WarmWords.read_word]
  by_cases h : i = 0
  · simp only [h,decide_true,ite_true]
    exact (warmSendWord_exact A k s s.rout).trans (by cases hr : s.rout <;> simp [warmNet,hr])
  · have base : (WarmWords.ofWarm (D k) s).rPhase.take 3 =
        tagWord (warmRTag s.rph) := warmRPhaseTag _ _
    have inj : Function.Injective (tagWord (t := 6)) := by decide
    have hv : (WarmWords.ofWarm (D k) s).view = word (SimQPT.view (F k) (D k)) s.view := rfl
    simp only [h,decide_false,Bool.false_eq_true,ite_false,base]
    cases hr : s.rph <;> simp only [warmRTag,inj.eq_iff]
    case start =>
      simp [warmNet,h,hr,hv,warmViewF1_exact]
      exact warmSetRecv_eq (D k) s .wait2 (.f1 s.view.f1) rfl
    all_goals
      simp only [show (1 : Fin 6) ≠ 0 by decide,show (2 : Fin 6) ≠ 0 by decide,
        show (3 : Fin 6) ≠ 0 by decide,show (4 : Fin 6) ≠ 0 by decide,
        show (5 : Fin 6) ≠ 0 by decide,ite_false]
      exact (warmRecvWord_exact (D k) s s.sout).trans
        (by cases hm : s.sout <;> simp [warmNet,h,hr,hm])

end QromOT.BatchOT.Global.CertifiedFixedCodec
