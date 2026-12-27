import QromOT.Grouped.EightCheckReal

/-! # The actual sender-side key hybrid as a one-check execution -/

noncomputable section
namespace QromOT.BatchOT.Grouped.Eight.Suite.Encoding
open Cslib Cslib.Quantum Cslib.Crypto.Protocols.UC Cslib.Crypto.Protocols.UC.Quantum
open Cslib.Crypto.Protocols.UC.Quantum.ProgrammableRO (State)
open Protocol QromOT.BatchOTq QromOT.BatchOT.Grouped.Eight.Ring
set_option synthInstance.maxSize 3000
set_option maxHeartbeats 1800000
variable {S : Suite}

namespace Checkpoint
variable {Sid W Ref : Type} [DecidableEq Sid] (sid : Sid)
  (T : S.Book) (k : S.KeysMsg) (r : S.TapeR) (s : S.TapeS)

theorem implements_real (h : Honest.packet T r = k) :
    Implements sid {0} (plainReal sid {0} S) (fun _ => T) (step k (realRule T k r))
      (fun x m => m.1 = toReal T k r s x ∧ localTable sid m.2 = T) := by
  constructor
  · exact fun _ _ h => h.2
  · rintro i x ⟨m,g⟩ ⟨rfl,hg⟩
    exact ⟨_,classical_real T k r s sid g h hg i x,⟨rfl,hg⟩,ForeignEq.refl _ _⟩
  · rintro c w x ⟨m,g⟩ ⟨hm,hg⟩ hc
    exact ⟨⟨hm,(preserved sid g {0} c hc w).trans hg⟩,rfl⟩

def patched (z : S.Masks) (K : SenderGame.Secrets S) :=
  program k z T (SenderGame.publicAt T K)

theorem round_one (hp : ∀ v : Pad, v + v = 0) (z : S.Masks) (K : SenderGame.Secrets S) :
    firstPacket (patched T k z K) (restored (SenderGame.branch K r r.choice) k z) = k := by
  have h : chosen (SenderGame.branch K r r.choice) (SenderGame.publicAt T K) (publicKeys T (SenderGame.branch K r r.choice)) = SenderGame.publicAt T K := by
    funext j
    unfold chosen
    split
    · rename_i e
      change j.2 = r.choice j.1 at e
      unfold SenderGame.publicAt
      rw [e]
      rfl
    · rfl
  unfold patched
  exact h ▸ first_program (SenderGame.branch K r r.choice) hp T k z (SenderGame.publicAt T K)

variable [Wires W] [Fintype Ref] [DecidableEq Ref]
  (E : S.Encoding Sid) (Y : E.CallerProgram W Bool) (ρ : Device W Ref)

def game (g : GlobalState S Sid) (f : Rule S) :=
  closed (E.compile sid (fun _ => T) (step k f) Y (.inl {}) g) ρ

theorem continue_real (ok : E.allowed sid {0} Y)
    (B : Base S Sid) (V : S.Book) (hp : ∀ v : Pad, v + v = 0) (z : S.Masks) (K : SenderGame.Secrets S) :
    let U := patched T k z K
    let r' := restored (SenderGame.branch K r r.choice) k z
    Honest.observe (E.kernel (plainReal sid {0} S) W Ref) Y
      (({r := r',s},fresh sid B U),ρ) =
      game sid U k E Y ρ (fresh sid B V) (realRule U k (SenderGame.branch K r r.choice)) := by
  dsimp only
  exact (implements_real sid _ k _ s (round_one T k r hp z K)).law E Y ok
    (.inl {}) _ ⟨rfl,local_fresh _ _ _⟩ _ (foreign_fresh _ _ _ _) ρ

end Checkpoint
end QromOT.BatchOT.Grouped.Eight.Suite.Encoding
