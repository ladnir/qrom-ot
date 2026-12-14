import EchoOT.BatchOT.Sender.Batch169
import EchoOT.Compressed.AsymRegev38

/-! # The growing Regev carrier and its ordered class solver -/

noncomputable section
namespace EchoOT.BatchOT.Global.M7Rate

open Cslib EchoOT.BatchOTq
open FS.Growing38

abbrev F (k : ℕ) : Params := params Regev.scheme k

instance pubNonempty : ∀ k, Nonempty (F k).RowPub := fun k => ⟨(0 : Bits (aSize k))⟩
instance seedNonempty : ∀ k, Nonempty (F k).Seed := fun k => ⟨(0 : Bits (digest k))⟩
instance outSeedNonempty : ∀ k, Nonempty (F k).OutSeed :=
  fun _ => ⟨fun _ _ => (0 : ZMod 2)⟩
instance oddNonempty : ∀ k, Nonempty {Δ : (F k).L // (F k).π Δ = 1} :=
  fun _ => ⟨⟨fun _ => 1, rfl⟩⟩
instance saltNonempty : ∀ k, Nonempty (F k).Salt := fun k => ⟨(0 : Bits (2 * k))⟩
instance offsetNonempty : ∀ k, Nonempty (F k).Offset := fun _ => ⟨(0 : Bits 0)⟩
instance outSaltNonempty : ∀ k, Nonempty (F k).OutSalt := fun k => ⟨(0 : Bits (n k))⟩
instance rowNonempty : ∀ k, Nonempty (F k).Row := fun k =>
  ⟨⟨0, by unfold rows n; omega⟩⟩
instance keyNonempty : ∀ k, Nonempty (F k).Key := fun k => ⟨(0 : Bits (keySize k))⟩

theorem outNonempty (k : ℕ) (d : Dom) : Nonempty ((F k).Out d) := by
  cases d
  · exact pubNonempty k
  · exact ⟨(0 : Bits 0)⟩
  · exact ⟨(0 : Bits (n k))⟩
  · exact keyNonempty k
  · exact ⟨(0 : Check.Seed (rows k) (checks k))⟩
  · exact ⟨(0 : Bits (tail k))⟩
  · exact ⟨(0 : ZMod 2)⟩
  · exact ⟨(0 : Bits (n k))⟩

instance tableNonempty : ∀ k, Nonempty (F k).Table := fun k =>
  ⟨fun a => by
    letI := outNonempty k a.1
    exact Classical.ofNonempty⟩

def config (k : ℕ) : CorruptSender.SimConfig (F k) where
  rows := List.finRange (rows k)
  checks := List.finRange (checks k)
  solve := CorruptSender.Batch169.finSolver
  keyMuls := samples k * n k

theorem config_correct (k : ℕ) : (config k).solve.Correct := fun _ _ _ =>
  ⟨fun _ h => CorruptSender.Batch169.finSolver_sound h,
    fun h => CorruptSender.Batch169.finSolver_complete h⟩


end EchoOT.BatchOT.Global.M7Rate
