import EchoOT.BatchOT.Global.M6HonestQPTFamilyActivation

/-! Decode each incoming word through the deployed interface, then run its word activation. -/

noncomputable section
set_option backward.isDefEq.respectTransparency false
namespace EchoOT.BatchOT.Global.M6HonestQPTFamily

open Cslib Cslib.Quantum Cslib.Probability Cslib.Crypto.Protocols.UC Cslib.Crypto.Protocols.UC.Quantum
open EchoOT.BatchOT EchoOT.BatchOTq M6NetworkPorts M6NetworkCodecs M6HonestQPTState M6PartyUniform
open M6HonestQPTReadWord M6HonestQPTField
open M6HonestQPTTags (CheckIndex)
open M6HonestQPTSender (OddWord)
open Turing.MultiTapeTM DepWordInterface
open ReceiverRuntime (Schedule)

variable {F : ℕ → Params} {Sid : Type} [Session Sid]
  [∀ k, Nonempty (F k).Table] [∀ k, Nonempty (F k).Seed] [∀ k, Nonempty (F k).OutSeed]
  [∀ k, Nonempty {Δ : (F k).L // (F k).π Δ = 1}]
  [∀ k, Nonempty (F k).Salt] [∀ k, Nonempty (F k).Offset] [∀ k, Nonempty (F k).OutSalt]
  (B : Data F) (D : ∀ k, Fields (F k)) (T : ∀ k, TapeFields (F k)) (sid : Sid)

abbrev Call := PPTParam 2 × (((exported D).Channel × List Bool) × List Bool)
abbrev callEnc := encHandlerCall (encPPTParam 2) (encFinite (exported D).Channel) encBits

def normalizeParty (k : ℕ) (q : List Bool) : List Bool :=
  word (partyRequest (F k) (D k)) (readWord (partyRequest (F k) (D k)) (0,.query) q)

def normalizeSchedule (k : ℕ) (q : List Bool) : List Bool :=
  word (schedule (F k) (D k)) (readWord (schedule (F k) (D k)) (.read 0) q)

def normalizeMemory (p : PPTParam 2) (s : List Bool) : List Bool :=
  (codec B D T sid p.secParam p.corrupted).enc ((codec B D T sid p.secParam p.corrupted).decode s)

def wordStep (R : ReadFields F sid) (A : Algebra F D) (G : Crypto F D T)
    (O : OddWord F T) (I : CheckIndex F D) (x : Call D) : M6HonestQPTSchedule.Raw :=
  let p := x.1
  let s := normalizeMemory B D T sid p x.2.2
  match x.2.1.1 with
  | .inl _ => pure (partyActivation D T p.secParam p.corrupted (normalizeParty D p.secParam x.2.1.2) s)
  | .inr _ => scheduleActivation B D T sid R A G O I p.secParam p.corrupted (normalizeSchedule D p.secParam x.2.1.2) s

set_option maxHeartbeats 5000000 in
theorem wordStep_exact (R : ReadFields F sid) (A : Algebra F D) (G : Crypto F D T)
    (O : OddWord F T) (I : CheckIndex F D) (hR : R.fallback = B.table) (x : Call D) :
    wordStep B D T sid R A G O I x = Step B D T sid x.1 x.2.1 x.2.2 := by
  rcases x with ⟨p,⟨tag,q⟩,s⟩
  cases tag with
  | inl u =>
    cases u
    let j := readWord (partyRequest (F p.secParam) (D p.secParam)) (0,.query) q
    rw [party_word B D T sid p (.inl (),q) s j (by rfl)]
    simp only [wordStep,normalizeMemory,normalizeParty]
    rw [partyActivation_exact B D T sid]
    rfl
  | inr u =>
    cases u
    let j := readWord (schedule (F p.secParam) (D p.secParam)) (.read 0) q
    rw [schedule_word B D T sid p (.inr (),q) s j (by rfl)]
    simp only [wordStep,normalizeMemory,normalizeSchedule]
    rw [scheduleActivation_exact B D T sid R A G O I hR (limit := p.replyBound)]
    let code := M6HonestQPTSeed.scheduleCode sid (B.enc p.secParam) (B.key p.secParam) p.secParam p.corrupted
      (B.seed p.secParam) (B.table p.secParam) j ((codec B D T sid p.secParam p.corrupted).decode s)
    let outWord (out : Option (FS.Message (F p.secParam)) × (machine B sid p.secParam p.corrupted).State) : List Bool × List Bool :=
      (word (realReply (F p.secParam) (D p.secParam)) out.1,(codec B D T sid p.secParam p.corrupted).enc out.2)
    have h := lower_source sid (M6HonestQPTInstall.activeParty (.inr j)) p.replyBound p.secParam code
    dsimp only at h
    change outWord <$> ProbOracleComp.simulate (rawInterpret (F p.secParam) sid
      (M6HonestQPTInstall.activeParty (.inr j)) p.replyBound) code = outWord <$> _
    rw [← h]
    have he : lendCard p.secParam (.inr j) = Equiv.equivOfIsEmpty Empty (Fin 0) := by
      ext x
      exact x.elim
    rw [he]
    rfl

end EchoOT.BatchOT.Global.M6HonestQPTFamily
