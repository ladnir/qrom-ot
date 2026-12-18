import QromOT.Grouped.Certified.Sender.CertificateAux.Classical

/-! # X4m2 (routed branch): the routed network activation is polynomial time

The routed real network carries one word channel whose first bit tags the party port (`false`,
the machine replies `.inl none`) or the network port (`true`, the network step on the schedule
word after the tag).

* `routedParty_ppt`: the party subcase (`step_routed_party`), a constant reply and the
  normalized state.
* `routedNet_ppt`: the network subcase (`step_routed_net`). X1n's program `hp : NetProgram Sid Op`
  is run at the network index of the decoded state (`NetIndex.enc`, polynomial time by
  `view_ppt`, the schedule normalization and `mem_ppt`), with no oracle (`isPPTOn_runEmptyOracle`):
  its output word is the reply word followed by the memory word (`network_word`, `word_prod`),
  split at the reply width. The program never queries, so the sampled program has the run of
  the `pure` activation against every oracle (`eval_run_empty`).
* `routed_ppt`: both, by the tag bit.
-/
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1600000
set_option synthInstance.maxSize 4096
namespace QromOT.BatchOT.Grouped.Lattice.Certified.SenderCert
open Cslib Cslib.Quantum Cslib.Probability Cslib.Crypto.Protocols.UC Cslib.Crypto.Protocols.UC.Quantum
open Cslib.Crypto.Protocols.UC.Quantum.Computational
open QromOT.BatchOTq QromOT.BatchOT.Grouped.Shape QromOT.BatchOT.Grouped.Shape.Encoding
open QromOT.BatchOT.Grouped.Lattice.FourWay QromOT.BatchOT.Grouped.Lattice.Certified.Seeded
open QromOT.BatchOT.Global.CertifiedNetworkPorts (word readWord readWord_word)
open QromOT.BatchOT.Global.CertifiedNetworkCodecs (partyRequest partyReply)
open Turing.MultiTapeTM ComputableInPolyTime
open Cslib.Encoding (encProd encBits encBool delimit undelimit dropDelimited)
open FS.Seeded FS.Growing Direct Gate SenderMachine

variable {Sid : Type} [Global.Session Sid]

/-- **A word program that returns `v` against every oracle, leaving it unchanged, evaluates to `v`
when run without an oracle.** -/
theorem eval_run_empty {Op : Type} (A : FunctionOracleComp Op (List Bool)) (v : List Bool)
    (h : ∀ (State : Type) (oracle : Op × List Bool → StateT State PMF (List Bool)) (s : State),
      ProbOracleComp.runWith oracle A s = PMF.pure (v, s)) :
    ProbComp.eval (A.run fun _ => pure []) = PMF.pure v := by
  rw [ProbOracleComp.eval_run]
  have h1 := h Unit (fun _ => StateT.lift (PMF.pure [])) ()
  rw [ProbOracleComp.runWith_lift] at h1
  have h2 := congrArg (PMF.map Prod.fst) h1
  rw [PMF.map_comp, PMF.pure_map] at h2
  simp only [ProbComp.eval_pure, ← OracleComp.evalWith_eq_interpret]
  exact (PMF.map_id _).symm.trans h2

theorem readWord_nil {Y : Type} (c : BitCode Y) (d : Y) (h : c.width ≠ 0) : readWord c d [] = d := by
  rw [QromOT.BatchOT.Global.CertifiedNetworkPorts.readWord, dif_neg]
  exact fun h' => h h'.symm

/-- The output word of the network program at the decoded network index, in the parameter of the
activation. -/
theorem net_word [DecidableEq Sid] (sid : Sid) (k : ℕ) (t s : List Bool) :
    (word (Wire.realReply ((stateDecode Sid k s).netIndex sid
        (readWord (Wire.schedule k) (.read 0) t)).view.k)
      (networkAt ((stateDecode Sid k s).netIndex sid (readWord (Wire.schedule k) (.read 0) t)).view.table
        ((stateDecode Sid k s).netIndex sid (readWord (Wire.schedule k) (.read 0) t)).C
        ((stateDecode Sid k s).netIndex sid (readWord (Wire.schedule k) (.read 0) t)).q
        ((stateDecode Sid k s).netIndex sid (readWord (Wire.schedule k) (.read 0) t)).mem).1 ++
      word (memoryCodeX2.code ((stateDecode Sid k s).netIndex sid
        (readWord (Wire.schedule k) (.read 0) t)).view.k)
      (networkAt ((stateDecode Sid k s).netIndex sid (readWord (Wire.schedule k) (.read 0) t)).view.table
        ((stateDecode Sid k s).netIndex sid (readWord (Wire.schedule k) (.read 0) t)).C
        ((stateDecode Sid k s).netIndex sid (readWord (Wire.schedule k) (.read 0) t)).q
        ((stateDecode Sid k s).netIndex sid (readWord (Wire.schedule k) (.read 0) t)).mem).2) =
      word (Wire.realReply k) (netOut sid k t s).1 ++ word (memoryCodeX2.code k) (netOut sid k t s).2 :=
  rfl

section Input
variable [DecidableEq Sid] (G : GateCircuit Sid) (sid : Sid) (w : Polynomial ℕ)
  {AQ AR : ℕ → Type} {LA : (k : ℕ) → ℕ → AQ k → Type}
  (external : Presentation (fun k => LA k k) (fun k => netSpec (AQ k) (AR k)))
  {X : Type} {enc : X ↪ List Bool} {p : X → PPTParam 0} {r s : X → List Bool}
  (hk : ComputableInPolyTime (fun x => (p x).secParam) enc encUnary)
  (hr : ComputableInPolyTime r enc encBits) (hs : ComputableInPolyTime s enc encBits)
  (W : SenderWords Sid)
include hk hr hs W

omit [DecidableEq Sid] hr in
/-- **The routed party subcase is polynomial time**: the activation of `step_routed_party`. -/
theorem routedParty_ppt :
    IsOraclePPTOn (Operation := DeviceOperation ⊕ Empty) enc (encProd encBits encBits)
      (fun x => (pure (false :: word (partyReply (batch (p x).secParam) (Wire.fields (p x).secParam))
        none, stateEnc Sid (p x).secParam (stateDecode Sid (p x).secParam (s x))) :
          FunctionOracleComp (DeviceOperation ⊕ Empty) (List Bool × List Bool))) := by
  have hnone : ComputableInPolyTime (fun x => word (partyReply (batch (p x).secParam)
      (Wire.fields (p x).secParam)) none) enc encBits := by
    have h := Wire.party_norm.reply.comp (hk.prod ((const ()).prod (const [])))
    refine h.of_enc_eq fun x => ?_
    have hn : Wire.party.words.replyNormalize (p x).secParam () [] =
        word (partyReply (batch (p x).secParam) (Wire.fields (p x).secParam))
          (readWord (partyReply (batch (p x).secParam) (Wire.fields (p x).secParam)) none []) := rfl
    show _ = Wire.party.words.replyNormalize (p x).secParam () []
    rw [hn, readWord_nil, encBits_apply]
    rw [Wire.partyReply_width']
    omega
  have hout := (bitsCons (const false) hnone).prod (norm_ppt (Sid := Sid) hk hs)
  exact hout.isOraclePPTOn

variable {Op : Type} [DecidableEq Op] [Finite Op] (hp : NetProgram Sid Op)
include hp

/-- **The routed network subcase is polynomial time**, by X1n's program. -/
theorem routedNet_ppt :
    IsOraclePPTOn (Operation := DeviceOperation ⊕ Empty) enc (encProd encBits encBits)
      (fun x => step G sid w external (p x) (.inl (.inr ()), true :: r x) (s x)) := by
  have hq : ComputableInPolyTime (fun x => word (Wire.schedule (p x).secParam)
      (readWord (Wire.schedule (p x).secParam) (.read 0) (r x))) enc encBits := by
    have h := (QromOT.BatchOT.Global.CertifiedPartyUniform.normalize_ppt Wire.schedule
      (fun _ => .read 0) Wire.valid_schedule Wire.default_schedule_ppt).comp (hk.prod hr)
    exact h
  have hm := mem_ppt (Sid := Sid) hk hs
  have hv := view_ppt hk hs W sid
  have hb : ComputableInPolyTime (fun x => (stateDecode Sid (p x).secParam (s x)).netIndex sid
      (readWord (Wire.schedule (p x).secParam) (.read 0) (r x))) enc (NetIndex.enc Sid) :=
    (hv.prod ((const ({0} : Finset (Fin 2))).prod (hq.prod hm))).of_enc_eq fun _ => rfl
  have hP := hp.ppt.isPPTOn_runEmptyOracle.preprocess hb
  have hwr : ComputableInPolyTime (fun x => (Wire.realReply (p x).secParam).width) enc encUnary :=
    Wire.width_realReply.comp hk
  have hkeep := keep_ppt hk hs W
  have hw' := hwr.comp (fst enc encBits)
  have ho := snd enc encBits
  have hH : ComputableInPolyTime (fun q : X × List Bool =>
      (true :: q.2.take (Wire.realReply (p q.1).secParam).width,
        wordsEnc (staticNorm Sid (p q.1).secParam (undelimit (s q.1)),
          cacheNorm Sid (p q.1).secParam (undelimit (dropDelimited (s q.1))),
          q.2.drop (Wire.realReply (p q.1).secParam).width))) (encProd enc encBits)
      (encProd encBits encBits) :=
    (bitsCons (const true) (bitsTakeWithInput ho hw')).prod
      (((hkeep.comp (fst _ _)).fst'.prod ((hkeep.comp (fst _ _)).snd'.prod
        (bitsDropWithInput ho hw'))).of_enc_eq (encD := encBits) fun _ => rfl)
  have hO := (hP.map_with (f := fun x o => (true :: o.take (Wire.realReply (p x).secParam).width,
        wordsEnc (staticNorm Sid (p x).secParam (undelimit (s x)),
          cacheNorm Sid (p x).secParam (undelimit (dropDelimited (s x))),
          o.drop (Wire.realReply (p x).secParam).width))) hH).isOraclePPTOn
    (Operation := DeviceOperation ⊕ Empty)
  refine hO.congr fun x State oracle st => ?_
  rw [step_routed_net, ProbOracleComp.runWith_pure, ProbOracleComp.runWith_sample, ProbComp.eval_map,
    eval_run_empty _ _ (fun State oracle s => hp.run_eq _ oracle s), PMF.pure_map, PMF.pure_map,
    QromOT.BatchOT.Global.CertifiedPartyUniform.word_prod, net_word,
    List.take_left' (QromOT.BatchOT.Global.CertifiedPartyUniform.length_word _ _),
    List.drop_left' (QromOT.BatchOT.Global.CertifiedPartyUniform.length_word _ _), stateEnc_memory]

/-- **The routed activation is polynomial time**, by its tag bit. -/
theorem routed_ppt :
    IsOraclePPTOn (Operation := DeviceOperation ⊕ Empty) enc (encProd encBits encBits)
      (fun x => step G sid w external (p x) (.inl (.inr ()), r x) (s x)) := by
  have hc := (ComputableInPolyTime.headD false (encA := encBool)).comp hr
  have ht := (ComputableInPolyTime.tail (encA := encBool)).comp hr
  have hyes := routedNet_ppt G sid w external hk ht hs W hp
  have hno := routedParty_ppt (Sid := Sid) hk hs W
  refine (IsOraclePPTOn.cond hc hyes hno).of_eq fun x => ?_
  simp only [Function.comp_apply]
  rcases r x with _ | ⟨_ | _, t⟩
  · exact (step_routed_party G sid w external (p x) [] (s x) rfl).symm
  · exact (step_routed_party G sid w external (p x) (false :: t) (s x) rfl).symm
  · rfl

end Input

end QromOT.BatchOT.Grouped.Lattice.Certified.SenderCert
