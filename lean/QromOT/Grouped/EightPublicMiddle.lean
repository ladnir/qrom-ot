import QromOT.Grouped.EightPublicClean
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
open Transcript.MaskGame.Stop
open QromOT.BatchOT.Grouped.Eight.Ring
variable (T : S.Book) (s : S.TapeS) (k : S.KeysMsg)
    (u : Correction S.n) (f : S.InputPairs → S.InputPairs)

def inner (d : Shifts) (c : S.G → Coins) (t : Tables S) :=
  𝔼 a, 𝔼 v, value sid E Y ρ B (withPads T s d t)
    (story T s k u f a (see T k d c) v)

theorem reorder (F : S.Book → Odd S → Shifts → (S.G → Coins) → Tables S → ℝ) :
    (𝔼 T, 𝔼 a, 𝔼 d, average (mu S) (fun c => 𝔼 t, F T a d c t)) =
    𝔼 d, average (mu S) (fun c => 𝔼 t, 𝔼 T, 𝔼 a, F T a d c t) := by
  have one {X : Type} [Fintype X] (p : X → (S.G → Coins) → ℝ) :
      (𝔼 x, average (mu S) (p x)) = average (mu S) (fun c => 𝔼 x, p x c) := by
    by_cases h : Nonempty X
    · simpa only [average_uniform] using average_comm (𝒰 X) (mu S) p
    · have : IsEmpty X := not_nonempty_iff.mp h
      simp [average]
  rw [show (𝔼 T, 𝔼 a, 𝔼 d, average (mu S) (fun c => 𝔼 t, F T a d c t)) =
          𝔼 T, 𝔼 d, 𝔼 a, average (mu S) (fun c => 𝔼 t, F T a d c t) from
    expect_congr rfl fun T _ => expect_comm ..,expect_comm]
  refine expect_congr rfl fun d _ => ?_
  simp_rw [one]
  refine congrArg (average (mu S)) (funext fun c => ?_)
  conv_rhs => rw [expect_comm]
  exact expect_congr rfl fun T _ => expect_comm ..

variable (d : Shifts) (c : S.G → Coins) (t : Tables S)

theorem inner_redraw :
    (𝔼 T, inner sid E Y ρ B T s k u f d c t) =
    𝔼 T, 𝔼 v, 𝔼 r, exposedMean sid E Y ρ B (withPads T s d t) s k r
      (packetOf s (see T k d c) v) u f := by
  rw [Transcript.LateSlots.redraw]
  refine expect_congr rfl fun T _ => ?_
  let g := fun U V (v : Pads S) r => 𝔼 a,
    value sid E Y ρ B (overlay (withPads T s d t) U V)
      (visible (overlay (withPads T s d t) U V) s k r (packetOf s (see T k d c) v) u f a)
  refine Eq.trans (b := 𝔼 U, 𝔼 V, 𝔼 v, 𝔼 r, g U V v r) ?_ ?_
  · refine expect_congr rfl fun U _ => expect_congr rfl fun V _ => ?_
    have eq : withPads (overlay T U V) s d t = overlay (withPads T s d t) U V := by
      funext ⟨q,i⟩
      cases q <;> simp [withPads,inject,Transcript.LateSlots.overlay]
    unfold inner
    have e : see (overlay T U V) k d c = see T k d c := by
      rfl
    rw [eq,e]
    have es (a v) : story (overlay T U V) s k u f a (see T k d c) v =
        story (overlay (withPads T s d t) U V) s k u f a (see T k d c) v := by
      simp only [story,visible,fixed,delta,payloadAt,rho,table,Transcript.LateSlots.overlay,withPads,inject]
    simp_rw [es]
    exact clean sid E Y ρ B (overlay (withPads T s d t) U V) s k u f (see T k d c)
  · have p := expect_comm (s := univ) (t := univ)
      (fun z : Tags S × Outputs S => fun y : Pads S × Rows S.G => g z.1 z.2 y.1 y.2)
    simp only [expect_prod] at p
    exact p

variable {l Q : ℕ} (M : SenderGame.OutputSpec S l)
    (hq : OracleComp.IsCostBounded (E.count W) Y Q)

include M hq in
theorem middle :
    |(𝔼 T, 𝔼 a, detached sid E Y ρ B T s k u (data S false) a) -
      𝔼 T, 𝔼 a, detached sid E Y ρ B T s k u (data S true) a| ≤ 4 * readCost S Q := by
  unfold detached
  rw [reorder,reorder]
  refine avg_le fun d => mean_le _ fun c => avg_le fun t => ?_
  change |(𝔼 T, inner sid E Y ρ B T s k u (data S false) d c t) -
    𝔼 T, inner sid E Y ρ B T s k u (data S true) d c t| ≤ _
  rw [inner_redraw,inner_redraw]
  exact avg_le fun T => avg_le fun v => both_halves sid E Y ρ B _ s k _ u M hq

end PublicRun
end QromOT.BatchOT.Grouped.Eight.Suite.Encoding
