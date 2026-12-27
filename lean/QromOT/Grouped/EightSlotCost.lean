import QromOT.Grouped.EightSlotClock

/-! # A single charge for the two families of hidden entries -/

noncomputable section
namespace QromOT.BatchOT.Grouped.Eight.Suite.Encoding.Transcript.LateSlots
open Cslib Cslib.Quantum Cslib.Crypto.Protocols.UC Cslib.Crypto.Protocols.UC.Quantum
open Cslib.Crypto.Protocols.UC.Quantum.ProgrammableRO (State)
open QromOT.BatchOT.Global.AuthenticatedAbsorb
open QromOT.BatchOT.Grouped.Eight.Ring Protocol
open Cslib.Probability.PMF Finset
open scoped BigOperators Classical
local notation "𝒰" => Cslib.Probability.PMF.uniformOfFintype
set_option synthInstance.maxSize 3000
set_option maxHeartbeats 1800000

variable {S : Suite}
variable {Sid W Ref : Type} [DecidableEq Sid] [Wires W] [Fintype Ref] [DecidableEq Ref]
    (sid : Sid) (E : S.Encoding Sid) (Y : E.CallerProgram W Bool) (ρ : Device W Ref)
    (g : GlobalState S Sid)
variable (T : S.Book) (U : Tags S) (V : Outputs S) (t : Split.Local S) (d : Odd S)

def salts (n m : Salt) := zeta (eta t n) m

def cost (S : Suite) (Q : ℕ) : ℝ :=
  4 * (Q * 2 / √(Fintype.card Salt)) + Q * 2 / √(Fintype.card (Odd S))

abbrev Rand (S : Suite) := Tags S × Outputs S × (S.J → Bit) × (Fin S.n → Msg)

def step (r a b' : Bool) (n m : Salt) (e : Odd S) (q : Rand S) :=
  run sid E Y ρ g T q.1 q.2.1 (pads (noise (salts t n m) q.2.2.1) q.2.2.2) e r r a b'

def total (r a b' : Bool) :=
  𝔼 n, 𝔼 m, 𝔼 e, 𝔼 q, step sid E Y ρ g T t r a b' n m e q

theorem resampling :
    total sid E Y ρ g T t false true true = total sid E Y ρ g T t true true true := by
  refine expect_congr rfl fun n _ => expect_congr rfl fun m _ => expect_congr rfl fun e _ => ?_
  simp only [QromOT.BatchOTq.expect_prod,step]
  have drop (U : Tags S) (V : Outputs S) w p :
      run sid E Y ρ g T U V (pads (noise (salts t n m) w) p) e false false true true =
      run sid E Y ρ g T U V (salts t n m) e false false true true := rfl
  simp only [drop,expect_const univ_nonempty]
  exact exact_swap sid E Y ρ g T (salts t n m) e

variable {Q : ℕ} (hq : OracleComp.IsCostBounded (E.count W) Y Q)

private theorem reorderFour {A B C D : Type} [Fintype A] [Fintype B] [Fintype C] [Fintype D]
    (f : A → B → C → D → ℝ) :
    (𝔼 n, 𝔼 m, 𝔼 e, 𝔼 q, f n m e q) = 𝔼 q, 𝔼 e, 𝔼 n, 𝔼 m, f n m e q := by
  have h := expect_comm (s := (univ : Finset (A × B))) (t := (univ : Finset (C × D)))
    (f := fun x y => f x.1 x.2 y.1 y.2)
  simp only [QromOT.BatchOTq.expect_prod] at h
  exact h.trans (expect_comm ..)

include hq in
theorem delay (r : Bool) :
    |total sid E Y ρ g T t r true true - total sid E Y ρ g T t r false false| ≤
      2 * (Q * 2 / √(Fintype.card Salt)) := by
  have commute (a b' : Bool) :
      total sid E Y ρ g T t r a b' =
        𝔼 q, 𝔼 e, 𝔼 n, 𝔼 m, step sid E Y ρ g T t r a b' n m e q := by
    exact reorderFour (step sid E Y ρ g T t r a b')
  conv_lhs => arg 1; lhs; rw [commute true true]
  conv_lhs => arg 1; rhs; rw [commute false false]
  conv_rhs => rw [two_mul]
  refine avg_le fun q => avg_le fun e => ?_
  refine (abs_sub_le _ (𝔼 n, 𝔼 m, step sid E Y ρ g T t r true false n m e q) _).trans
    (add_le_add ?_ ?_)
  · exact avg_le fun n => delay_output sid E Y ρ g T q.1 q.2.1
      (pads (noise (eta t n) q.2.2.1) q.2.2.2) e hq r
  · conv_lhs => arg 1; lhs; rw [expect_comm]
    conv_lhs => arg 1; rhs; rw [expect_comm]
    exact avg_le fun m => delay_tag sid E Y ρ g T q.1 q.2.1
      (pads (noise (zeta t m) q.2.2.1) q.2.2.2) e hq r

def played (f : Trial S) :=
  score sid E Y ρ g (f T t).1 (f T t).2

def fixed (f : Trial S) :=
  𝔼 n, 𝔼 m, 𝔼 e, 𝔼 w, 𝔼 p, 𝔼 R,
    played sid E Y ρ g R (pads (noise (diff (salts t n m) e) w) p) f

def games (f : Trial S) :=
  𝔼 n, 𝔼 m, 𝔼 e, 𝔼 q : Rand S,
    played sid E Y ρ g (overlay T q.1 q.2.1)
      (pads (noise (diff (salts t n m) e) q.2.2.1) q.2.2.2) f

theorem games_eq (f : Trial S) :
    fixed sid E Y ρ g t f = 𝔼 T, games sid E Y ρ g T t f := by
  unfold fixed games
  conv_rhs => rw [expect_comm]
  refine expect_congr rfl fun n _ => ?_
  conv_rhs => rw [expect_comm]
  refine expect_congr rfl fun m _ => ?_
  conv_rhs => rw [expect_comm]
  refine expect_congr rfl fun e _ => ?_
  simp only [QromOT.BatchOTq.expect_prod]
  rw [expect_comm]
  simp_rw [expect_comm (s := (univ : Finset (S.J → Bit))) (t := (univ : Finset S.Book))]
  rw [expect_comm]
  refine Eq.trans (redraw (S := S) _) ?_
  refine expect_congr rfl fun _ _ => expect_congr rfl fun _ _ => expect_congr rfl fun _ _ => ?_
  exact expect_comm ..

theorem live :
    games sid E Y ρ g T t translated = total sid E Y ρ g T t false false false := by
  refine expect_congr rfl fun n _ => expect_congr rfl fun m _ =>
    expect_congr rfl fun e _ => expect_congr rfl fun q _ => ?_
  let l := pads (noise (salts t n m) q.2.2.1) q.2.2.2
  have eq : banks T q.1 q.2.1 l e false false false false =
      visible (overlay T q.1 q.2.1) l := by
    funext x
    rw [← overlay_visible]
    rcases x with ⟨_|_|_,_⟩ <;> rfl
  unfold step run
  rw [show banks T q.1 q.2.1 (pads (noise (salts t n m) q.2.2.1) q.2.2.2) e false false false false = _ from eq]
  rfl

include hq in
theorem hidden :
    |total sid E Y ρ g T t true false false - games sid E Y ρ g T t split| ≤
      Q * 2 / √(Fintype.card (Odd S)) := by
  refine avg_le fun n => avg_le fun m => ?_
  conv_lhs => arg 1; lhs; rw [expect_comm]
  conv_lhs => arg 1; rhs; rw [expect_comm]
  refine avg_le fun q => ?_
  let l := pads (noise (salts t n m) q.2.2.1) q.2.2.2
  have drop (e : Odd S) : played sid E Y ρ g (overlay T q.1 q.2.1) (diff l e) split =
      played sid E Y ρ g (overlay T q.1 q.2.1) l split := rfl
  change |(𝔼 e, run sid E Y ρ g T q.1 q.2.1 l e true true false false) -
      (𝔼 e, played sid E Y ρ g (overlay T q.1 q.2.1) (diff l e) split)| ≤ _
  simp only [drop,expect_const univ_nonempty]
  exact erase sid E Y ρ g T q.1 q.2.1 l hq

include hq in
theorem fixed_bound :
    |fixed sid E Y ρ g t translated - fixed sid E Y ρ g t split| ≤ cost S Q := by
  rw [games_eq,games_eq]
  refine avg_le fun T => ?_
  rw [live]
  have a := delay sid E Y ρ g T t hq false
  have b := delay sid E Y ρ g T t hq true
  have c := hidden sid E Y ρ g T t hq
  rw [resampling] at a
  rw [abs_sub_comm] at a
  unfold cost
  refine (abs_sub_le _ (total sid E Y ρ g T t true true true) _).trans ?_
  exact (add_le_add a ((abs_sub_le _ _ _).trans (add_le_add b c))).trans (by linarith)

end QromOT.BatchOT.Grouped.Eight.Suite.Encoding.Transcript.LateSlots
