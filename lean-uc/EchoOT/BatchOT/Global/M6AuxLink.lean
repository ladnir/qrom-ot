/-
Copyright (c) 2026 Peter Rindal. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
Authors: Peter Rindal
-/

import CslibFrontier.Crypto.Protocols.UC.Quantum.QPT.AdviceLink
import CslibFrontier.Crypto.Protocols.UC.Quantum.QPT.DependentPointLaw
import CslibFrontier.Computability.Probabilistic.Oracle.SubstitutionGrowth
import CslibFrontier.Tactic.RealizePPT

/-! # Passing the reduction's classical input to a hosted QPT machine

This extends the dependent link proof to a word-dependent initial state.
The caller sees a polynomial-time projection of the input. The hosted
algorithm can initialize its state from the rest, including fixed tape
words. The state need not be computable from the security parameter alone.
-/
noncomputable section
set_option backward.isDefEq.respectTransparency false
namespace Cslib.Crypto.Protocols.UC.Quantum

open Cslib.Quantum Cslib.Probability Turing.MultiTapeTM

variable {n : ℕ} {O : ℕ → Type} {ιI ιS : ℕ → Type}
  {LI I : (κ : ℕ) → ιI κ → Type} {L S : (κ : ℕ) → ιS κ → Type}
  {M : (κ : ℕ) → Finset (Fin n) → QMachine (O κ) (LI κ) (I κ) (L κ) (S κ)}
  {iI : DepWordInterface I} {iS : DepWordInterface S}
  {cardI : (κ : ℕ) → ιI κ → ℕ} {lendI : ∀ κ i, LI κ i ≃ Fin (cardI κ i)}
  {cardS : (κ : ℕ) → ιS κ → ℕ} {lendS : ∀ κ q, L κ q ≃ Fin (cardS κ q)}
  [∀ κ, Wires (O κ)] {Z : DepQEnvironmentOn L S}


namespace DepQEnvironmentOn

variable (C : Finset (Fin n))
  (boot : ∀ k, List Bool → ProbComp (M k C).State)
  (project : List Bool → List Bool)

def linkInput (Z : DepQEnvironmentOn L S) (M : (k : ℕ) → Finset (Fin n) →
    QMachine (O k) (LI k) (I k) (L k) (S k)) (C : Finset (Fin n))
    (boot : ∀ k, List Bool → ProbComp (M k C).State) (project : List Bool → List Bool) :
    DepQEnvironmentOn LI I where
  Reg k := Z.Reg k ⊕ O k
  init k z := zeroExtend (Z.init k (project z)) (Wires.card (O k))
  prog k z := (({M k C with init := boot k z} : QMachine _ _ _ _ _).host (Z.Reg k)).link
    (Z k (project z))

theorem ppt_linkInput
    (ownZ : ∀ κ, WirePos (Z.Reg κ))
    (hprog : IsOraclePPTOn (Operation := DeviceOperation ⊕ iS.Channel) encEnvParam encBool
      (fun e : EnvParam => qLowerWith (iS.atParam e.secParam) (lendS e.secParam)
        (ownZ e.secParam) e.replyBound (Z e.secParam e.aux)))
    (cert : DepQPTCertificate M iI iS lendI lendS)
    (hboot : IsPPTOn encEnvParam encBits (fun e =>
      (cert.codec e.secParam C).enc <$> boot e.secParam e.aux))
    (hp : ComputableInPolyTime project encBits encBits)
    (cap : EnvParam → ℕ)
    (hcap : ComputableInPolyTime cap encEnvParam encUnary)
    (hreach : ∀ (e : EnvParam) (pos : WirePos (Z.Reg e.secParam ⊕ O e.secParam)) (State : Type)
      (oracle : (DeviceOperation ⊕ iI.Channel) × List Bool → StateT State PMF (List Bool))
      (sO : State) (s0 : (M e.secParam C).State), s0 ∈ (boot e.secParam e.aux).eval.support →
      QRepliesFitOn (M e.secParam C) (iI.atParam e.secParam) (iS.atParam e.secParam)
        (lendI e.secParam) pos e.replyBound (cap e) oracle
        (Z e.secParam (project e.aux)) s0 sO) :
    IsOraclePPTOn (Operation := DeviceOperation ⊕ iI.Channel) encEnvParam encBool
      (fun e : EnvParam => qLowerWith (iI.atParam e.secParam) (lendI e.secParam)
        (WirePos.interleave (ownZ e.secParam) (cert.own e.secParam)) e.replyBound
        ((Z.linkInput M C boot project) e.secParam e.aux)) := by
  let param : EnvParam → PPTParam n := fun e => ⟨e.secParam, e.replyBound, C⟩
  let envParam : EnvParam → EnvParam := fun e => ⟨e.secParam, cap e, project e.aux⟩
  have hparam : ComputableInPolyTime param encEnvParam (encPPTParam n) := by realize_ppt [param]
  have henv : ComputableInPolyTime envParam encEnvParam encEnvParam := by realize_ppt [envParam]
  let ValidState : Type :=
    { x : EnvParam × List Bool //
      x.2 ∈ Set.range (cert.codec (param x.1).secParam (param x.1).corrupted).enc }
  let encValid : ValidState ↪ List Bool :=
    (Function.Embedding.subtype _).trans (encProd encEnvParam encBits)
  have hval : ComputableInPolyTime (fun x : ValidState => x.val)
      encValid (encProd encEnvParam encBits) :=
    ComputableInPolyTime.of_eq fun _ => rfl
  have hinitBase : IsPPTOn encEnvParam (encProd encEnvParam encBits) fun e =>
      (fun w => (e, w)) <$>
        ((cert.codec (param e).secParam (param e).corrupted).enc <$>
          boot e.secParam e.aux) :=
    hboot.keep_input
  have hinitValid : IsPPTOn encEnvParam encValid fun e =>
      (fun s => (⟨(e, (cert.codec (param e).secParam (param e).corrupted).enc s),
        ⟨s, rfl⟩⟩ : ValidState)) <$>
        boot e.secParam e.aux := by
    rw [isPPTOn_iff_encoded] at hinitBase ⊢
    refine hinitBase.congr fun e => ?_
    simp only [encValid, Function.Embedding.trans_apply, ProbComp.eval_map, PMF.map_comp,
      Function.comp_def]
    rfl
  let handler (x : ValidState) :=
    qLinkHandleDepWith (List.take 1) M iI iS lendI lendS cert.own cert.codec (param x.val.1)
  have hhandler := isOraclePPTOn_qLinkHandleDep_take_one cert (input := encValid)
    (param := fun x : ValidState => param x.val.1) (by realize_ppt)
  let growth (x : ValidState) (w : List Bool) :=
    cert.growth (param x.val.1) (callDecoder.decode w).1
  have hgrowthProj : ComputableInPolyTime
      (fun pair : ValidState × List Bool => (param pair.1.val.1, (callDecoder.decode pair.2).1))
      (encProd encValid encBits) (encProd (encPPTParam n) encBits) := by
    have hd := callDecoder.computableInPolyTime.comp (ComputableInPolyTime.snd encValid encBits)
    realize_ppt
  have hstep := IsOraclePPTOn.run_interpret_preprocess_open_of_bounded_growth
    (operationEncoding := encFinite (DeviceOperation ⊕ iS.Channel)) hprog
    (prepare := fun x : ValidState => envParam x.val.1) (by realize_ppt)
    (handler := handler) hhandler (initial := fun x : ValidState => x.val.2) (by realize_ppt)
    (fun x state => state ∈ Set.range
      (cert.codec (param x.val.1).secParam (param x.val.1).corrupted).enc)
    (fun x => x.property) (growth := growth) (cert.growth_poly.comp hgrowthProj.polyBounded_length)
    (by
      rintro x ⟨d | c, w⟩ state hstate result hmem
      · change result ∈ OracleComp.support ((·, state) <$> _) at hmem
        rw [OracleComp.mem_supportWith_map_iff] at hmem
        obtain ⟨r, _, rfl⟩ := hmem
        exact ⟨hstate, Nat.le_add_right _ _⟩
      · exact cert.preserve_qWordHandle _ _ _ hstate _
          (support_simulate_remapQuery_subset _ _ hmem))
  refine ((hinitValid.isOraclePPTOn.bind hstep).map (f := Prod.fst) (by realize_ppt)).congr
    fun e State oracle s => ?_
  change _ = ProbOracleComp.runWith oracle (qLowerWith (iI.atParam e.secParam) _ _ _
    ((({M e.secParam C with init := boot e.secParam e.aux} : QMachine _ _ _ _ _).host (Z.Reg e.secParam)).link (Z e.secParam (project e.aux)))) s
  simp only [Machine.link, qLowerWith_bind, qLowerWith_sample, qLowerWith_map,
    ProbOracleComp.runWith_map, ProbOracleComp.runWith_bind, ProbOracleComp.runWith_sample,
    ProbComp.eval_map, PMF.bind_map, PMF.map_bind, Function.comp_def]
  refine PMF.bind_congr_on_support _ _ _ fun s0 hs0 => ?_
  have hstepLaw := congrArg (PMF.map (Prod.map Prod.fst id))
    (runWith_qLinkHandle_take_one (fun _ => M e.secParam)
      (iI.atParam e.secParam) (iS.atParam e.secParam)
      (fun _ => lendI e.secParam) (fun _ => lendS e.secParam) (fun _ => cert.own e.secParam)
      (fun _ => cert.codec e.secParam) (param e) (cap e) (ownZ e.secParam)
      (Z e.secParam (project e.aux)) oracle s0 s (hreach e _ State oracle s s0 hs0))
  rw [← qLinkHandleDepWith_atParam (M := M) (iI := iI) (iS := iS)
    (lendI := lendI) (lendS := lendS) _ cert.own cert.codec (param e), PMF.map_comp] at hstepLaw
  refine hstepLaw.trans (congrArg (fun f => PMF.map f _) ?_)
  funext ⟨⟨a, next⟩, t⟩
  rfl

/-- Loading a polynomial input does not enlarge the quantum advice. -/
theorem IsQPTWithAdvice.linkInput {a : QuantumAdvice}
    (hZ : Z.IsQPTWithAdvice iS lendS a) (cert : DepQPTCertificate M iI iS lendI lendS)
    (hboot : IsPPTOn encEnvParam encBits (fun e =>
      (cert.codec e.secParam C).enc <$> boot e.secParam e.aux))
    (hp : ComputableInPolyTime project encBits encBits)
    (hMR : QMachine.IsDepReplyBounded M iI iS lendI) :
    (Z.linkInput M C boot project).IsQPTWithAdvice iI lendI a.interleave := by
  obtain ⟨own,hprog,helem,hadvice⟩ := hZ
  obtain ⟨bound,hpoly,hle⟩ := hMR
  obtain ⟨c,d,hcd⟩ := hpoly.exists_le
  let param : EnvParam → PPTParam n := fun e => ⟨e.secParam, e.replyBound, C⟩
  let cap : EnvParam → ℕ := fun e => c * ((encPPTParam n (param e)).length + 1) ^ d
  refine ⟨fun k => WirePos.interleave (own k) (cert.own k),
    ppt_linkInput C boot project own hprog cert hboot hp cap (by realize_ppt [cap, param]) ?_,
    fun k z => queriesSatisfy_host_link
      ({M k C with init := boot k z} : QMachine _ _ _ _ _) _ _
      (helem k (project z)) (cert.elementary k C),
    fun k z => (hadvice k (project z)).interleave (cert.own k)⟩
  intro e pos _ oracle sO s0 _
  apply QRepliesFitOn.mono_cap _ (hcd (param e))
  exact QRepliesFitOn.of_global (M e.secParam C) (iI.atParam e.secParam) (iS.atParam e.secParam)
    (lendI e.secParam) pos e.replyBound (bound (param e)) oracle
    (fun q e' s x hx => hle (param e) q _ s x hx) _ _ _

end DepQEnvironmentOn
end Cslib.Crypto.Protocols.UC.Quantum
