import QromOT.Efficiency.Honest.FamilyAux

/-! Exact pure and scheduled branches of the native dependent word activation. -/

noncomputable section
set_option backward.isDefEq.respectTransparency false
namespace QromOT.BatchOT.Global.HonestQPTFamily

open Cslib Cslib.Probability Cslib.Crypto.Protocols.UC Cslib.Crypto.Protocols.UC.Quantum
open Turing.MultiTapeTM DepWordInterface
open QromOT.BatchOT QromOT.BatchOTq CertifiedNetworkPorts CertifiedNetworkCodecs HonestQPTState CertifiedPartyUniform
open HonestQPTInstall (activeParty installedInterpret)

variable {F : ℕ → Params} {Sid : Type} [Session Sid]
  [∀ k, Nonempty (F k).Table] [∀ k, Nonempty (F k).Seed] [∀ k, Nonempty (F k).OutSeed]
  [∀ k, Nonempty {Δ : (F k).L // (F k).π Δ = 1}]
  [∀ k, Nonempty (F k).Salt] [∀ k, Nonempty (F k).Offset] [∀ k, Nonempty (F k).OutSalt]
  (B : Data F) (D : ∀ k, Fields (F k)) (T : ∀ k, TapeFields (F k)) (sid : Sid)

theorem party_word (p : PPTParam 2) (req : (exported D).Channel × List Bool) (s : List Bool)
    (j : Fin 2 × BatchInput (F p.secParam))
    (h : (exported D).decodeQuery p.secParam req.1 req.2 = .inl j) :
    Step B D T sid p req s =
      let k := p.secParam
      let C := p.corrupted
      let st := (codec B D T sid k C).decode s
      let out := AuthenticatedReal.partyKernel sid (B.enc k) (B.key k) k C j.1 j.2 st
      pure ((exported D).reply k (.inl j) out.1,(codec B D T sid k C).enc out.2) := by
  unfold Step qWordHandleDep qWordHandle
  have hh : ((exported D).atParam p.secParam).decodeQuery req.1 req.2 = .inl j := h
  generalize ((exported D).atParam p.secParam).decodeQuery req.1 req.2 = q at hh ⊢
  subst q
  dsimp only
  erw [party_pure,qLowerWith_pure,map_pure]

theorem schedule_word (p : PPTParam 2) (req : (exported D).Channel × List Bool) (s : List Bool)
    (q : ReceiverRuntime.Schedule (F p.secParam))
    (h : (exported D).decodeQuery p.secParam req.1 req.2 = .inr q) :
    Step B D T sid p req s =
      let k := p.secParam
      let C := p.corrupted
      let st := (codec B D T sid k C).decode s
      let pos := WirePos.frame (own (F := F) (Sid := Sid) k) 0 (lendCard k (.inr q))
      (fun out => ((exported D).reply k (.inr q) out.1,(codec B D T sid k C).enc out.2)) <$>
        qLowerWith ((CertifiedSetupWords.words F sid).atParam k) ((CertifiedSetupWords.presentation F sid).lend k)
          pos p.replyBound
          (ProbOracleComp.simulate (fun a => ProbOracleComp.simulate (CertifiedSimLower.replace BasisGates.load)
              (installedInterpret sid (activeParty (.inr q)) a))
            (HonestQPTSeed.scheduleCode sid (B.enc k) (B.key k) k C (B.seed k) (B.table k) q st)) := by
  unfold Step qWordHandleDep qWordHandle
  have hh : ((exported D).atParam p.secParam).decodeQuery req.1 req.2 = .inr q := h
  generalize ((exported D).atParam p.secParam).decodeQuery req.1 req.2 = j at hh ⊢
  subst j
  dsimp only
  let k := p.secParam
  let C := p.corrupted
  let st := (codec B D T sid k C).decode s
  have he := HonestQPTSeed.activation sid (B.enc k) (B.key k) (B.seed k) (B.table k) k C q st
  change (((machine B sid k C).handle (.inr q)).run st) = _ at he
  erw [he]
  rfl

end QromOT.BatchOT.Global.HonestQPTFamily
