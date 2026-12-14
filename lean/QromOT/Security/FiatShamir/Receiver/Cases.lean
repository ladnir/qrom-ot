import QromOT.Security.FiatShamir.Receiver.Counts
import QromOT.Security.FiatShamir.Sender.Cases
import QromOT.Concrete.Reference.CompactConcrete
import QromOT.Security.Receiver.ClippedCase

/-! # The corrupt-receiver bound for the four-round protocol -/
noncomputable section
namespace QromOT.BatchOT.FS
open QromOT.BatchOTq Cslib Cslib.Quantum Cslib.Crypto.Protocols.UC Cslib.Crypto.Protocols.UC.Quantum
open OracleComp (IsCostBounded)
open QromOT.BatchOTq.Final.Batch169
variable {P : Params} [Nonempty P.Table] [Nonempty P.Seed] [Nonempty P.OutSeed]
  [Nonempty {Δ : P.L // P.π Δ = 1}] [Nonempty P.Salt] [Nonempty P.Offset] [Nonempty P.OutSalt]

/-- Distinguishing advantage against the existing interactive receiver simulator
composed with the four-round adapter, at the original caller's query counts. -/
def NativeReceiverCase (encS : ProbComp P.EncCoins) (keyS : ProbComp P.KeyCoins)
    (cfg : CorruptSender.SimConfig P) (H : Receiver.Rows.RowHiding P) : Prop :=
  ∀ {Q R : Type} {L : ℕ → Q → Type} (A : SenderSim.RealAdv P Q R L)
    (Z : QEnvironment 2 (BatchInput P) (OTOutput P.Output) Q R (fun _ => LP P) L)
    (κ : ℕ) (z : List Bool) (Qm Qb : ℕ) (c : ℝ), 0 < c →
    let caller := ((((A κ {1}).liftRight (LP P) (partySpec 2 (BatchInput P) (OTOutput P.Output))).host
      (Z.Reg κ)).link (Z κ z))
    IsCostBounded (portCost (ReceiverExchange.outerPrice true)) caller Qm →
    IsCostBounded (portCost (ReceiverExchange.outerPrice false)) caller Qb →
    (qAdvantage (protocol P encS keyS)
      ((fbatchOT P).toQ (LP := fun _ => LP P) (LB := fun _ _ => Empty)).toQProtocol A
      (Final.idealAdvC (ReceiverExchange.interactiveAdversary A) (Compact.Dispatch.simAll P encS keyS cfg H))
      {1} Z κ z : ℝ) ≤ Receiver.Case.clippedReceiverBound H c Qm Qb

theorem nativeReceiverCase (encS : ProbComp P.EncCoins) (keyS : ProbComp P.KeyCoins)
    (cfg : CorruptSender.SimConfig P) (H : Receiver.Rows.RowHiding P) (hS : encS.eval = P.encLaw) :
    NativeReceiverCase encS keyS cfg H := by
  intro Q R L A Z κ z Qm Qb c hc caller hm hb
  let A' := ReceiverExchange.interactiveAdversary A
  have pm : ReceiverExchange.lowerPrice (P := P) true = mainCost P := by
    funext q
    rcases q with _ | _ | q <;> try rfl
    cases q <;> first | rfl | (rename_i q; cases q <;> rfl)
  have pb : ReceiverExchange.lowerPrice (P := P) false = QromOT.BatchOTq.bindCost P := by
    funext q
    rcases q with _ | _ | q <;> try rfl
    cases q <;> first | rfl | (rename_i q; cases q <;> rfl)
  have hm' := ReceiverExchange.adaptedPrice A true κ (Z κ z) hm
  have hb' := ReceiverExchange.adaptedPrice A false κ (Z κ z) hb
  rw [pm] at hm'
  rw [pb] at hb'
  have h := receiverCase_idealAdvC_le_counts encS keyS cfg H
    (Receiver.Case.receiverCase_clipped encS keyS hS H hc) (A := A') (Z := Z) hm' hb'
  rw [← compact_qAdvantage_eq encS keyS cfg H A' Z κ z {1}] at h
  unfold qAdvantage qExec at h ⊢
  rw [ReceiverExchange.realExecution A encS keyS κ (Z κ z) (Z.init κ z)] at h
  exact h

/-- Changing the expansion of the binary check matrix leaves the encryption and its
row-hiding witness unchanged. -/
def gridHiding (H : Receiver.Rows.RowHiding P) (hw : P.w ≤ 3200 * 64)
    (cols : Words → Fin 3200 → P.Row → ZMod 2) : Receiver.Rows.RowHiding (withGrid P hw cols) where
  Tail := H.Tail
  replaceTail := H.replaceTail
  dist := H.dist
  dist_nonneg := H.dist_nonneg
  dist_le_one := H.dist_le_one
  test_le := H.test_le
  replace_label := H.replace_label
  τ := H.τ
  τ_nonneg := H.τ_nonneg
  mean_sq := H.mean_sq

def referenceHiding : Receiver.Rows.RowHiding reference :=
  gridHiding QromOT.BatchOT.Receiver.Hiding169.rowHiding169 (by decide) column

def compactHiding : Receiver.Rows.RowHiding compact :=
  gridHiding (Soft169.Receiver.rowHiding Soft169.BCH.encode Soft169.BCH.decode) (by decide) column
section
local instance : Nonempty reference.Seed := inferInstanceAs (Nonempty Instance.batch169.Seed)
local instance : Nonempty reference.OutSeed := inferInstanceAs (Nonempty Instance.batch169.OutSeed)
local instance : Nonempty reference.Salt := inferInstanceAs (Nonempty Instance.batch169.Salt)
local instance : Nonempty reference.Offset := inferInstanceAs (Nonempty Instance.batch169.Offset)
local instance : Nonempty reference.OutSalt := inferInstanceAs (Nonempty Instance.batch169.OutSalt)
local instance : Nonempty reference.RowPub := inferInstanceAs (Nonempty Instance.batch169.RowPub)
local instance : Nonempty {Δ : reference.L // reference.π Δ = 1} := inferInstanceAs (Nonempty {Δ : Instance.batch169.L // Instance.batch169.π Δ = 1})

theorem referenceReceiverCase : NativeReceiverCase (P := reference) encS169 keyS169 refSimConfig referenceHiding :=
  nativeReceiverCase (P := reference) _ _ _ _ encS169_eval
end

section
local instance : Nonempty compact.Seed := inferInstanceAs (Nonempty Soft169.profile.Seed)
local instance : Nonempty compact.OutSeed := inferInstanceAs (Nonempty Soft169.profile.OutSeed)
local instance : Nonempty compact.Salt := inferInstanceAs (Nonempty Soft169.profile.Salt)
local instance : Nonempty compact.Offset := inferInstanceAs (Nonempty Soft169.profile.Offset)
local instance : Nonempty compact.OutSalt := inferInstanceAs (Nonempty Soft169.profile.OutSalt)
local instance : Nonempty compact.RowPub := inferInstanceAs (Nonempty Soft169.profile.RowPub)
local instance : Nonempty {Δ : compact.L // compact.π Δ = 1} := inferInstanceAs (Nonempty {Δ : Soft169.profile.L // Soft169.profile.π Δ = 1})

theorem compactReceiverCase : NativeReceiverCase (P := compact) Soft169.encS Soft169.keyS compactSimConfig compactHiding :=
  nativeReceiverCase (P := compact) _ _ _ _ (ProbComp.eval_uniform Soft169.EncCoins)
end

end QromOT.BatchOT.FS
