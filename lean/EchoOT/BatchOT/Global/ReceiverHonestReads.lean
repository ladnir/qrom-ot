import EchoOT.BatchOT.Global.ReceiverRuntimeCosts

/-! # Private reads of the honest-packet programming hybrid -/

noncomputable section
namespace EchoOT.BatchOT.Global.ReceiverHonestReads

open Cslib Cslib.Quantum Cslib.Crypto.Protocols.UC
open EchoOT.BatchOT EchoOT.BatchOTq Compact
open OracleComp (IsQueryBounded)

variable {P : Params} {W : Type}

def packetRead (dflt : P.Table) (c : SendCoins P) (K : P.Flight1) :
    ProbOracleComp (ROPorts P W) P.Packet :=
  readEval dflt (packetReads K) (packetReads₂ K) (fun T => Sender.packet T c K)

def tagRead (dflt : P.Table) (c : SendCoins P) (ρ : P.Seed) :
    ProbOracleComp (ROPorts P W) ((P.Check → ZMod 2 → ZMod 2) × P.L) :=
  readEval dflt (tagReads ρ) (tagReads₂ c ρ) (fun T => (Sender.tags T c ρ, Sender.delta T c ρ))

variable {ι : Type} {I : ι → Type} {M : Machine I (ROPorts P W)} {T : P.Table}
  {H : P.BindTable} {s : M.State}

theorem packetRead_correct (hr : AnswersReads M T H s) (dflt : P.Table)
    (c : SendCoins P) (K : P.Flight1) :
    M.runFrom (packetRead dflt c K) s = pure (Sender.packet T c K,s) :=
  runFrom_readEval hr _ _ _ _ (fun _ h => packetReads₂_congr K h)
    (fun _ h₁ h₂ => packet_congr c K h₁ h₂)

theorem tagRead_correct (hr : AnswersReads M T H s) (dflt : P.Table)
    (c : SendCoins P) (ρ : P.Seed) :
    M.runFrom (tagRead dflt c ρ) s = pure ((Sender.tags T c ρ,Sender.delta T c ρ),s) :=
  runFrom_readEval hr _ _ _ _ (fun _ h => tagReads₂_congr c ρ h)
    (fun _ h₁ h₂ => tags_congr c ρ h₁ h₂)

theorem packetRead_cost (dflt : P.Table) (c : SendCoins P) (K : P.Flight1) :
    IsQueryBounded (packetRead (W := W) dflt c K) (5 * Fintype.card P.Row + 1) := by
  refine (readEval_isBounded _ _ _ _ _ (packetReads₂_card_le K)).mono ?_
  have := packetReads_card_le K
  omega

theorem tagRead_cost (dflt : P.Table) (c : SendCoins P) (ρ : P.Seed) :
    IsQueryBounded (tagRead (W := W) dflt c ρ) (2 * Fintype.card P.Check + 2) := by
  have h₁ : (tagReads (P := P) ρ).card ≤ 2 := (Finset.card_insert_le _ _).trans (by simp)
  have h₂ (T : P.Table) : (tagReads₂ c ρ T).card ≤ 2 * Fintype.card P.Check := by
    unfold tagReads₂
    exact Finset.card_image_le.trans (by simp [Nat.mul_comm])
  exact (readEval_isBounded _ _ _ _ _ h₂).mono (by omega)

end EchoOT.BatchOT.Global.ReceiverHonestReads
