import QromOT.Grouped.SceneLaw
import QromOT.Grouped.CheckReal
import QromOT.Grouped.FirstGame

/-! # The actual sender-side key hybrid as a one-check execution -/

noncomputable section
namespace QromOT.BatchOT.Grouped.Shape.Encoding
open Cslib Cslib.Quantum Cslib.Crypto.Protocols.UC Cslib.Crypto.Protocols.UC.Quantum
open Cslib.Crypto.Protocols.UC.Quantum.ProgrammableRO (State)
open QromOT.BatchOTq
set_option synthInstance.maxSize 2400
set_option maxHeartbeats 900000
variable {P : Params} {S : Shape P}

namespace Checkpoint
variable {Sid W Ref : Type} [DecidableEq Sid] (sid : Sid)
  (T : S.Table) (k : S.First) (r : S.Receiver) (s : S.Sender)

theorem implements_real (h : first T r = k) :
    Implements sid {0} (plainReal sid {0} S) (fun _ => T) (step k (realRule T k r))
      (fun x m => m.1 = toReal T k r s x ∧ localTable sid m.2 = T) := by
  constructor
  · exact fun _ _ h => h.2
  · rintro i x ⟨m,g⟩ ⟨rfl,hg⟩
    exact ⟨_,classical_real T k r s sid g h hg i x,⟨rfl,hg⟩,ForeignEq.refl _ _⟩
  · rintro c w x ⟨m,g⟩ ⟨hm,hg⟩ hc
    exact ⟨⟨hm,(preserved sid {0} g c hc w).trans hg⟩,rfl⟩

def publicKeys (T : S.Table) (K : S.G → S.A → P.KeyCoins) : S.Keys :=
  fun j => P.pubKey (T ⟨.matrix,j.1⟩) (K j.1 j.2)

def patched (z : S.Masks) (K : S.G → S.A → P.KeyCoins) :=
  program k z T (publicKeys T K)

theorem round_one (hp : ∀ v : P.Pad, v + v = 0) (z : S.Masks) (K : S.G → S.A → P.KeyCoins) :
    first (patched T k z K) (restored (branch K r r.choice) k z) = k := by
  have h : chosen (branch K r r.choice) (publicKeys T K) (pub T (branch K r r.choice)) = publicKeys T K := by
    funext j
    unfold chosen
    split
    · rename_i e
      change j.2 = r.choice j.1 at e
      unfold publicKeys
      rw [e]
      rfl
    · rfl
  unfold patched
  exact h ▸ first_program (branch K r r.choice) hp T k z (publicKeys T K)

variable [Wires W] [Fintype Ref] [DecidableEq Ref]
  (E : S.Encoding Sid) (Y : E.CallerProgram W Bool) (ρ : Device W Ref)

def game (g : GlobalState S Sid) (f : Rule S) :=
  closed (E.compile sid (fun _ => T) (step k f) Y (.inl {}) g) ρ

theorem continue_real (ok : E.allowed sid {0} Y)
    (B : Base S Sid) (V : S.Table) (hp : ∀ v : P.Pad, v + v = 0) (z : S.Masks) (K : S.G → S.A → P.KeyCoins) :
    let U := patched T k z K
    let r' := restored (branch K r r.choice) k z
    E.continueReal sid Y ρ B s U k r' =
      game sid U k E Y ρ (fresh sid B V) (realRule U k (branch K r r.choice)) := by
  dsimp only
  unfold continueReal play
  rw [PMF.pure_bind]
  exact (implements_real sid _ k _ s (round_one T k r hp z K)).law E Y ok
    (.inl {}) _ ⟨rfl,local_fresh _ _ _⟩ _ (foreign_fresh _ _ _ _) ρ

end Checkpoint
end QromOT.BatchOT.Grouped.Shape.Encoding
