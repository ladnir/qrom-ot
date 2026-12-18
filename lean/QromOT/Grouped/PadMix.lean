import QromOT.Grouped.PadReindex
/-! # Cancelling the difference with the caller's actual scheduled continuation -/
noncomputable section
namespace QromOT.BatchOT.Grouped.Shape.Encoding
open Cslib Cslib.Quantum Cslib.Crypto.Protocols.UC Cslib.Crypto.Protocols.UC.Quantum
open Cslib.Crypto.Protocols.UC.Quantum.ProgrammableRO (State)
open QromOT.BatchOTq
set_option synthInstance.maxSize 2400
set_option maxHeartbeats 900000
variable {P : Params} {S : Shape P}

namespace Transcript
open Finset Cslib.Probability.PMF
open scoped Classical BigOperators
local notation "𝒰" => Cslib.Probability.PMF.uniformOfFintype
open QromOT.BatchOTq.Receiver.Rows
open PadSwap (Shift swap realView fakeView)

variable {Sid W Ref : Type} [DecidableEq Sid] [Wires W] [Fintype Ref] [DecidableEq Ref]
    (sid : Sid) (E : S.Encoding Sid) (Y : E.CallerProgram W Bool) (ρ : Device W Ref)
    (g : GlobalState S Sid)

variable (H : RowHiding P) (T : S.Table) (s : S.Sender) (h : BitVec P.wb)
    (v : Tails H S) (split : Bool) [Disclosure S.codec]
    (both : Passive.BothTails P H)

def keptScore :=
  setupScore sid E Y ρ g T s h (fun k =>
    packet H T s k (keep H T true k) v (encode T s (difference T s h split k)))

include both in
theorem oracle_pads (x : S.Draw) :
    padScore sid E Y ρ g H T s h v split false x x.2.1 =
      keptScore sid E Y ρ g H (setPads T x.2.1) (withSeeds s x.1) h v split := by
  have he : pads H T s h v split false x = fun k =>
      packet H T s k (keep H T true k) v (encode (setPads T x.2.1) (withSeeds s x.1)
        (difference T s h split k)) := by
    funext k
    exact packet_view H both (setPads T x.2.1) s k (keep H T true k) v
      (difference T s h split k) x.1
  unfold padScore
  rw [he]
  rfl

include both in
theorem oracle_mean :
    padMean sid E Y ρ g H T s h v split false =
      𝔼 z, 𝔼 J, keptScore sid E Y ρ g H (setPads T J) (withSeeds s z) h v split := by
  unfold padMean
  simp only [oracle_pads sid E Y ρ g H T s h v split both,expect_prod,expect_const univ_nonempty]

def combined :=
  𝔼 r, 𝔼 z, 𝔼 T, keptScore sid E Y ρ g H T (withSeeds {s with base := r} z) h v split

include both in
theorem combined_eq :
    combined sid E Y ρ g H s h v split =
      𝔼 T, 𝔼 r, padMean sid E Y ρ g H T {s with base := r} h v split false := by
  simp only [combined,oracle_mean sid E Y ρ g H _ _ h v split both]
  conv_rhs => rw [expect_comm]
  refine expect_congr rfl fun r _ => ?_
  conv_rhs => rw [expect_comm]
  exact expect_congr rfl fun z _ => fresh_pads _

include both in
theorem pads_loss [Nonempty S.Table] [Nonempty S.First] [Nonempty (Shift P.L)] {Q : ℕ}
    (hq : OracleComp.IsCostBounded (E.count W) Y Q) :
    |combined sid E Y ρ g H s h v false - combined sid E Y ρ g H s h v true| ≤
      2 * (Q * 2 / √(Fintype.card (Shift P.L))) := by
  rw [combined_eq sid E Y ρ g H s h v false both,combined_eq sid E Y ρ g H s h v true both]
  refine avg_le fun B => ?_
  let m := 𝔼 r, padMean sid E Y ρ g H B {s with base := r} h v false true
  rw [two_mul]
  refine (abs_sub_le _ m _).trans (add_le_add ?_ ?_)
  · exact avg_le fun r => pad_step_loss sid E Y ρ g H B {s with base := r} h v false hq
  · unfold m
    rw [pad_middle sid E Y ρ g H B s h v both,abs_sub_comm]
    exact avg_le fun r => pad_step_loss sid E Y ρ g H B {s with base := r} h v true hq

end Transcript
end QromOT.BatchOT.Grouped.Shape.Encoding
