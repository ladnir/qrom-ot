import QromOT.Security.FiatShamir.Passive.Counts

/-! # The passive four-round security bound at the two MLWE profiles -/
noncomputable section
namespace QromOT.BatchOT.FS
open QromOT.BatchOTq Cslib Cslib.Quantum Cslib.Crypto.Protocols.UC Cslib.Crypto.Protocols.UC.Quantum
open QromOT.BatchOTq.Final.Batch169
open OracleComp (IsCostBounded)
open Field64
variable {P : Params}

set_option maxRecDepth 8192 in
/-- Only the encryption and its decryption-error bound change between the profiles. -/
def compactSound : compact.Sound :=
  { referenceSound with
    decFail := (Soft169.sound Soft169.BCH.encode Soft169.BCH.decode).decFail
    dec_correct := (Soft169.sound Soft169.BCH.encode Soft169.BCH.decode).dec_correct }

variable [Nonempty P.Table] [Nonempty P.Seed] [Nonempty P.OutSeed] [Nonempty P.RowPub]
  [Nonempty {Δ : P.L // P.π Δ = 1}] [Nonempty P.Salt] [Nonempty P.Offset] [Nonempty P.OutSalt]

def NativePassiveCase (encS : ProbComp P.EncCoins) (keyS : ProbComp P.KeyCoins)
    (cfg : CorruptSender.SimConfig P) (H : Receiver.Rows.RowHiding P) (S : P.Sound) : Prop :=
  ∀ {Q R : Type} {L : ℕ → Q → Type} (A : SenderSim.RealAdv P Q R L)
    (Z : QEnvironment 2 (BatchInput P) (OTOutput P.Output) Q R (fun _ => LP P) L)
    (κ : ℕ) (z : List Bool) (Qm Qb : ℕ),
    let caller := ((((A κ ∅).liftRight (LP P) (partySpec 2 (BatchInput P) (OTOutput P.Output))).host
      (Z.Reg κ)).link (Z κ z))
    IsCostBounded (portCost (ReceiverExchange.outerPrice true)) caller Qm →
    IsCostBounded (portCost (ReceiverExchange.outerPrice false)) caller Qb →
    let B := PassiveExchange.interactiveAdversary A
    (qAdvantage (protocol P encS keyS)
      ((fbatchOT P).toQ (LP := fun _ => LP P) (LB := fun _ _ => Empty)).toQProtocol A
      (Final.idealAdvC B (Compact.Dispatch.simAll P encS keyS cfg H)) ∅ Z κ z : ℝ) ≤
      BatchOTq.Passive.εP P S H Qm Qb + ((Sender.KeyGame P keyS).adv (Z.linkWith
        (Compact.Dispatch.redC keyS B (fun _ => Compact.Dispatch.redSel P encS keyS H)) ∅) κ z : ℝ)

theorem nativePassiveCase (encS : ProbComp P.EncCoins) (keyS : ProbComp P.KeyCoins)
    (cfg : CorruptSender.SimConfig P) (H : Receiver.Rows.RowHiding P) (S : P.Sound)
    (hk : keyS.eval = P.keyLaw) (he : encS.eval = P.encLaw)
    (fmt : Passive.HonestFormat P) (tails : Passive.BothTails P H) :
    NativePassiveCase encS keyS cfg H S := by
  intro Q R L A Z κ z Qm Qb caller hm hb B
  have pm : ReceiverExchange.lowerPrice (P := P) true = mainCost P := by
    funext q
    rcases q with _ | _ | q <;> try rfl
    cases q <;> first | rfl | (rename_i q; cases q <;> rfl)
  have pb : ReceiverExchange.lowerPrice (P := P) false = BatchOTq.bindCost P := by
    funext q
    rcases q with _ | _ | q <;> try rfl
    cases q <;> first | rfl | (rename_i q; cases q <;> rfl)
  have hm' := PassiveExchange.adaptedPrice A true κ (Z κ z) hm
  have hb' := PassiveExchange.adaptedPrice A false κ (Z κ z) hb
  rw [pm] at hm'
  rw [pb] at hb'
  have h := passiveCase_idealAdvC_le_counts encS keyS cfg H
    (BatchOTq.Passive.Case.passiveCase encS keyS H S hk he fmt tails) (A := B) (Z := Z) hm' hb'
  have hc := compact_transfer encS keyS cfg H B Z κ z ∅ _ h
  unfold qAdvantage qExec at hc ⊢
  rw [PassiveExchange.realExecution A encS keyS κ (Z κ z) (Z.init κ z)] at hc
  exact hc
section
local instance : Nonempty reference.Seed := inferInstanceAs (Nonempty Instance.batch169.Seed)
local instance : Nonempty reference.OutSeed := inferInstanceAs (Nonempty Instance.batch169.OutSeed)
local instance : Nonempty reference.Salt := inferInstanceAs (Nonempty Instance.batch169.Salt)
local instance : Nonempty reference.Offset := inferInstanceAs (Nonempty Instance.batch169.Offset)
local instance : Nonempty reference.OutSalt := inferInstanceAs (Nonempty Instance.batch169.OutSalt)
local instance : Nonempty reference.RowPub := inferInstanceAs (Nonempty Instance.batch169.RowPub)
local instance : Nonempty {Δ : reference.L // reference.π Δ = 1} := inferInstanceAs (Nonempty {Δ : Instance.batch169.L // Instance.batch169.π Δ = 1})

theorem referencePassiveCase : NativePassiveCase (P := reference) encS169 keyS169 refSimConfig referenceHiding referenceSound :=
  nativePassiveCase (P := reference) encS169 keyS169 refSimConfig referenceHiding referenceSound keyS169_eval encS169_eval honestFormat169 bothTails169
end

section
local instance : Nonempty compact.Seed := inferInstanceAs (Nonempty Soft169.profile.Seed)
local instance : Nonempty compact.OutSeed := inferInstanceAs (Nonempty Soft169.profile.OutSeed)
local instance : Nonempty compact.Salt := inferInstanceAs (Nonempty Soft169.profile.Salt)
local instance : Nonempty compact.Offset := inferInstanceAs (Nonempty Soft169.profile.Offset)
local instance : Nonempty compact.OutSalt := inferInstanceAs (Nonempty Soft169.profile.OutSalt)
local instance : Nonempty compact.RowPub := inferInstanceAs (Nonempty Soft169.profile.RowPub)
local instance : Nonempty {Δ : compact.L // compact.π Δ = 1} := inferInstanceAs (Nonempty {Δ : Soft169.profile.L // Soft169.profile.π Δ = 1})

theorem compactPassiveCase : NativePassiveCase (P := compact) Soft169.encS Soft169.keyS compactSimConfig compactHiding compactSound :=
  nativePassiveCase (P := compact) Soft169.encS Soft169.keyS compactSimConfig compactHiding compactSound (ProbComp.eval_uniform Soft169.KeyCoins) (ProbComp.eval_uniform Soft169.EncCoins) (fun _ _ _ _ _ _ => rfl) (Soft169.bothTails Soft169.BCH.encode Soft169.BCH.decode)
end

end QromOT.BatchOT.FS
