import QromOT.Efficiency.Honest.Family

/-! Initializer, lending and gate discipline of the real word family. -/

noncomputable section
set_option backward.isDefEq.respectTransparency false
namespace QromOT.BatchOT.Global.HonestQPTFamily

open Cslib Cslib.Probability Cslib.Crypto.Protocols.UC Cslib.Crypto.Protocols.UC.Quantum
open Turing.MultiTapeTM DepWordInterface
open QromOT.BatchOT QromOT.BatchOTq CertifiedNetworkPorts CertifiedNetworkCodecs HonestQPTState CertifiedPartyUniform
open OracleComp (QueriesSatisfy)

variable {F : ℕ → Params} {Sid : Type} [Session Sid]
  [∀ k, Nonempty (F k).Table] [∀ k, Nonempty (F k).Seed] [∀ k, Nonempty (F k).OutSeed]
  [∀ k, Nonempty {Δ : (F k).L // (F k).π Δ = 1}]
  [∀ k, Nonempty (F k).Salt] [∀ k, Nonempty (F k).Offset] [∀ k, Nonempty (F k).OutSalt]
  (B : Data F) (D : ∀ k, Fields (F k)) (T : ∀ k, TapeFields (F k)) (sid : Sid)

theorem init_ppt (w : HonestQPTFrame.FieldWidths F D T)
    (hs : IsPPTOn (encPPTParam 2) encBits
      (fun p => word (sendCoins (F p.secParam) (T p.secParam)) <$> B.sendDraw p.secParam))
    (hr : IsPPTOn (encPPTParam 2) encBits
      (fun p => word (recvCoins (F p.secParam) (T p.secParam) (D p.secParam)) <$> B.recvDraw p.secParam)) :
    IsPPTOn (encPPTParam 2) encBits
      (fun p => (codec B D T sid p.secParam p.corrupted).enc <$> (machine B sid p.secParam p.corrupted).init) := by
  have hk : ComputableInPolyTime (fun p : PPTParam 2 => p.secParam) (encPPTParam 2) encUnary := by fun_prop
  exact HonestQPTInit.init_ppt F D T sid B.enc B.key B.sendDraw B.recvDraw hs hr
    ((HonestQPTFrame.senderBlank_ppt w).comp hk) ((HonestQPTFrame.receiverBlank_ppt w).comp hk)

omit [∀ k, Nonempty (F k).Table] [∀ k, Nonempty (F k).Seed] [∀ k, Nonempty (F k).OutSeed]
  [∀ k, Nonempty {Δ : (F k).L // (F k).π Δ = 1}]
  [∀ k, Nonempty (F k).Salt] [∀ k, Nonempty (F k).Offset] [∀ k, Nonempty (F k).OutSalt] in
theorem lends_zero :
    DepLift.HasLendCard 2 (exported D) (fun _ _ => 0) := ComputableInPolyTime.const 0

theorem party_pure (k : ℕ) (C : Finset (Fin 2))
    (j : Fin 2 × BatchInput (F k)) (s : (machine B sid k C).State) :
    (((machine B sid k C).handle (.inl j)).run s) =
      pure (AuthenticatedReal.partyKernel sid (B.enc k) (B.key k) k C j.1 j.2 s) := by
  have hCases : ∀ C : Finset (Fin 2), C = ∅ ∨ C = {0} ∨ C = {1} ∨ C = Finset.univ := by decide
  rcases hCases C with rfl | rfl | rfl | rfl <;> rfl

omit [∀ k, Nonempty (F k).Table] [∀ k, Nonempty (F k).Seed] [∀ k, Nonempty (F k).OutSeed]
  [∀ k, Nonempty {Δ : (F k).L // (F k).π Δ = 1}]
  [∀ k, Nonempty (F k).Salt] [∀ k, Nonempty (F k).Offset] [∀ k, Nonempty (F k).OutSalt] in
private theorem installed_elementary {L : Type} (k : ℕ) (i : Fin 2) (a : ReceiverPhysicalTrigger.Action (F k)) :
    QueriesSatisfy IsElementaryReq (ProbOracleComp.simulate (CertifiedSimLower.replace BasisGates.load)
      (HonestQPTInstall.installedInterpret (Lend := L) sid i a)) := by
  apply CertifiedSimLower.lower_elementary BasisGates.load (fun _ => BasisGates.load_elementary)
  rcases a with ⟨g,x⟩ | q
  · unfold HonestQPTInstall.installedInterpret HonestQPTAtomic.read
    apply (OracleComp.queriesSatisfy_map_iff _ _).mpr
    unfold ReceiverBasisRead.readWord
    apply QueriesSatisfy.bind
    · exact .query (Or.inr ⟨_,rfl⟩)
    intro _
    apply QueriesSatisfy.bind
    · exact .query trivial
    intro _
    apply QueriesSatisfy.bind
    · exact .query trivial
    intro y
    apply QueriesSatisfy.bind
    · exact .query (Or.inr ⟨y,rfl⟩)
    exact fun _ => .pure _
  · exact .pure _

theorem elementary (k : ℕ) (C : Finset (Fin 2)) (q) (s : (machine B sid k C).State) :
    QueriesSatisfy IsElementaryReq (((machine B sid k C).handle q).run s) := by
  rcases q with j | q
  · rw [party_pure B sid k C j s]
    exact .pure _
  · have h := HonestQPTSeed.activation sid (B.enc k) (B.key k) (B.seed k) (B.table k) k C q s
    change (((machine B sid k C).handle (.inr q)).run s) = _ at h
    rw [h]
    apply CertifiedSimLower.satisfies_simulate (p := fun _ => True) (fun _ => trivial)
    · intro a _
      exact installed_elementary sid k _ a
    · exact .of_forall (fun _ => trivial) _

end QromOT.BatchOT.Global.HonestQPTFamily
