import QromOT.Grouped.EightMaskGame

/-! # Delaying the pad and shift tables until the first reply -/

noncomputable section
namespace QromOT.BatchOT.Grouped.Eight.Suite.Encoding.Transcript.MaskGame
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
open LateSlots
variable {Sid W Ref : Type} [DecidableEq Sid] [Wires W] [Fintype Ref] [DecidableEq Ref]
    (sid : Sid) (E : S.Encoding Sid) (Y : E.CallerProgram W Bool) (ρ : Device W Ref)
    (g : GlobalState S Sid)

def nonceOf : S.Address → Option Nonce
  | ⟨.shift,i⟩ => some i.1
  | ⟨.pad,i⟩ => some i.1
  | _ => none

def cellsAt (S : Suite) (n : Nonce) : Set S.Address := {a | nonceOf a = some n}

def conceal (T : S.Book) (n : Nonce) : S.Book
  | ⟨.shift,i⟩ => if i.1 = n then 0 else T ⟨.shift,i⟩
  | ⟨.pad,i⟩ => if i.1 = n then 0 else T ⟨.pad,i⟩
  | a => T a

theorem cells_disjoint : Pairwise (Function.onFun Disjoint (cellsAt S)) := by
  intro n m h
  apply Set.disjoint_left.mpr
  exact fun _ hx hy => h (Option.some.inj (Eq.trans (Eq.symm hx) hy))

theorem off (T : S.Book) (n : Nonce) (a : S.Address) (ha : a ∉ cellsAt S n) :
    conceal T n a = T a := by
  rcases a with ⟨p,i⟩
  cases p with
  | shift | pad => exact ite_eq_right (fun e => ha (congrArg some e))
  | _ => rfl

def early (sim : Bool) : Trial S := fun T t =>
  let F := real T t sim
  (switch (conceal T t.s.ξ) (books T t F), present T t F)

def freshPads (b : Retain S) (sim : Bool) (v : Array8 S) : Trial S := fun T t =>
  let F := randomize T t b sim v
  (switch (conceal T t.s.ξ) (books T t F), present T t F)

def side (sim : Bool) : Trial S := if sim then translated else programmed

theorem before (T : S.Book) (s : S.TapeS) (h : Digest)
    {Q : ℕ} (hq : OracleComp.IsCostBounded (E.count W) Y Q) (sim : Bool) :
    |(𝔼 n, played sid E Y ρ g T (resample s h n) (early sim)) -
     (𝔼 n, played sid E Y ρ g T (resample s h n) (side sim))| ≤
       Q * 2 / √(Fintype.card Nonce) := by
  unfold side
  simp_rw [← original]
  exact key_loss sid E Y ρ g hq
    (fun n => present T (resample s h n) (real T (resample s h n) sim))
    (conceal T) T (fun n => books T (resample s h n) (real T (resample s h n) sim))
    (cellsAt S) cells_disjoint (off T)

section
variable [Fintype Sid] (enc : ProbComp Coins)

private noncomputable instance senderFinite : Fintype S.TapeS :=
  Fintype.ofInjective (fun s : S.TapeS => (s.ξ,s.η,s.coins,s.difference,s.ζ))
    (by rintro ⟨_,_,_,_,_⟩ ⟨_,_,_,_,_⟩ h; simp_all)

theorem prefix_bound {Q : ℕ} (hq : OracleComp.IsCostBounded (E.count W) Y Q) (sim : Bool) :
    |(compare E sid enc Y ρ (early sim) true).toReal -
     (compare E sid enc Y ρ (side sim) true).toReal| ≤ Q * 2 / √(Fintype.card Nonce) := by
  rw [reorder E sid enc Y ρ (early sim) (by intros; rfl),
    reorder E sid enc Y ρ (side sim) (by intros; cases sim <;> rfl),mean_draw,mean_draw]
  refine avg_le fun b => ?_
  rw [bind_apply_toReal,bind_apply_toReal]
  refine average_gap_le _ fun s => ?_
  simp only [ordered,mean_draw]
  refine avg_le fun T => avg_le fun h => ?_
  exact before sid E Y ρ (Encoding.fresh sid b (fun x => b (sid,x))) T s h hq sim

end

end QromOT.BatchOT.Grouped.Eight.Suite.Encoding.Transcript.MaskGame
