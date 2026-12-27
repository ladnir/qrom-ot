import QromOT.Grouped.EightPublicErase
noncomputable section
namespace QromOT.BatchOT.Grouped.Eight.Suite.Encoding
open Cslib Cslib.Quantum Cslib.Crypto.Protocols.UC Cslib.Crypto.Protocols.UC.Quantum
open Cslib.Crypto.Protocols.UC.Quantum.ProgrammableRO (State)
open Protocol QromOT.BatchOTq QromOT.BatchOT.Grouped.Eight.Ring
set_option synthInstance.maxSize 3000
set_option maxHeartbeats 1500000
variable {S : Suite}

namespace PublicRun
open Honest
open Finset Cslib.Probability.PMF
open scoped Classical BigOperators
local notation "𝒰" => Cslib.Probability.PMF.uniformOfFintype


open Transcript.LateSlots (Odd Tags Outputs overlay)

open QromOT.BatchOT.Grouped.Eight.Suite.Encoding.Transcript (avg_le)
variable {Sid W Ref : Type} [DecidableEq Sid] [Wires W] [Fintype Ref] [DecidableEq Ref]
    (sid : Sid) (E : S.Encoding Sid) (Y : E.CallerProgram W Bool) (ρ : Device W Ref)
    (B : Base S Sid)
variable (T : S.Book) (s : S.TapeS) (k : S.KeysMsg) (r : Rows S.G) (L : Body S.G)
    (u : Correction S.n) (f : S.InputPairs → S.InputPairs)
    (U : Tags S) (V : Outputs S) (δ : Odd S) (w : S.J → Bit) (p : Fin S.n → Msg)


def flipChoice (c : Bits S.n) : Bits S.n := fun j => c j + 1
variable {d : ℕ} (M : SenderGame.OutputSpec S d)

def translate (δ : Odd S) : Equiv.Perm (Rows S.G) :=
  Equiv.addRight (fun i => liftBits M u.1 (fun _ => 1) i • δ.val)

theorem translated (a : S.G × Index → Bit) :
    mix a (translate u M δ r) = mix a r + dot a (liftBits M u.1 (fun _ => 1)) • δ.val :=
  mix_eff_const ..

theorem flip_recover :
    choose S (translate u M δ r) u = flipChoice (choose S r u) := by
  funext j
  change u.2 j + S.π (mix (S.B u.1 j) (translate u M δ r)) = _
  rw [translated,liftBits,(onto M u.1 (fun _ => 1)).choose_spec j,one_smul,map_add,δ.property]
  exact (add_assoc ..).symm

theorem unchanged :
    visible T s k (translate u M δ r) L u f δ = visible T s k r L u f δ := by
  simp only [visible,fixed,payloadAt,translated,CorruptSender.Proofs.lam_add_smul S.π δ.property]

def retain (a : Bits S.n) (m : S.InputPairs) : S.InputPairs :=
  fun j h => if h = a j then m j h else 0

def partialMean (complement : Bool) :=
  𝔼 r : Rows S.G, let a := choose S r u; exposedMean sid E Y ρ B T s k r L u (retain (if complement then flipChoice a else a))

include M in
theorem reverse :
    partialMean sid E Y ρ B T s k L u false = partialMean sid E Y ρ B T s k L u true := by
  unfold partialMean exposedMean
  dsimp only [Bool.false_eq_true,↓reduceIte]
  rw [expect_comm]
  conv_rhs => rw [expect_comm]
  refine expect_congr rfl fun U _ => ?_
  rw [expect_comm]
  conv_rhs => rw [expect_comm]
  refine expect_congr rfl fun V _ => ?_
  rw [expect_comm]
  conv_rhs => rw [expect_comm]
  refine expect_congr rfl fun δ _ =>
    Fintype.expect_equiv (translate u M δ) _ _ fun r => ?_
  rw [flip_recover,show flipChoice (flipChoice (choose S r u)) = choose S r u by
    funext j; simp [flipChoice,add_assoc,zmod2_add_self],unchanged]
  simp

variable {Q : ℕ} (hq : OracleComp.IsCostBounded (E.count W) Y Q)

include M hq in
theorem both_halves :
    |(𝔼 r, exposedMean sid E Y ρ B T s k r L u (data S false)) -
     (𝔼 r, exposedMean sid E Y ρ B T s k r L u (data S true))| ≤
        4 * readCost S Q := by
  rw [show (4:ℝ) = 2+2 by norm_num,add_mul]
  refine (abs_sub_le _ (partialMean sid E Y ρ B T s k L u false) _).trans (add_le_add ?_ ?_)
  · refine avg_le fun r => agree sid E Y ρ B T s k r L u _ hq _ fun m j => ?_
    simp [data,retain]
  · rw [reverse sid E Y ρ B T s k L u M]
    refine avg_le fun r => agree sid E Y ρ B T s k r L u _ hq _ fun m j => ?_
    simp [data,retain,flipChoice]

end PublicRun
end QromOT.BatchOT.Grouped.Eight.Suite.Encoding
