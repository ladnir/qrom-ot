import QromOT.Grouped.Redraw
/-! # The receiver hybrid chain on the protocol's actual sampler -/
noncomputable section
namespace QromOT.BatchOT.Grouped.Shape.Encoding
open Cslib Cslib.Quantum Cslib.Crypto.Protocols.UC Cslib.Crypto.Protocols.UC.Quantum
open Cslib.Crypto.Protocols.UC.Quantum.ProgrammableRO (State)
open QromOT.BatchOTq
set_option synthInstance.maxSize 2400
set_option maxHeartbeats 360000
variable {P : Params} {S : Shape P}

namespace Transcript
open Finset Cslib.Probability.PMF
open scoped Classical BigOperators
local notation "𝒰" => Cslib.Probability.PMF.uniformOfFintype
open QromOT.BatchOTq.Receiver.Rows
open Hidden (Odd Masks Noise)

variable [Nonempty (Odd P)] [Nonempty P.Salt] [Nonempty P.OutSalt] [Nonempty P.Offset]
  [Nonempty S.codec.Random] (enc : ProbComp P.EncCoins)
variable {Sid W Ref : Type} [DecidableEq Sid] [Wires W] [Fintype Ref] [DecidableEq Ref]
    (sid : Sid) (E : S.Encoding Sid) (Y : E.CallerProgram W Bool) (ρ : Device W Ref)
    (g : GlobalState S Sid)

variable [∀ z, Nonempty (S.Value z)] (h : BitVec P.wb)


def start := mean enc fun s => 𝔼 T, score sid E Y ρ g (fun _ => T) (actual T s)

def flow (split : Bool) := mean enc fun s => 𝔼 T, bodyScore sid E Y ρ g s h T split

def finish := mean enc fun s => 𝔼 p, 𝔼 T, idealScore T s h p sid E Y ρ g

variable {Q : ℕ} (hq : OracleComp.IsCostBounded (E.count W) Y Q)
include hq in
theorem start_flow :
    |start enc sid E Y ρ g - (𝔼 a, flow enc sid E Y ρ g a false)| ≤
      2 * (Q * 2 / √(Fintype.card P.Salt)) := by
  unfold start flow mean
  rw [across]
  change |mean enc _ - mean enc _| ≤ _
  rw [redraw_salt,redraw_salt enc (fun s => 𝔼 a, 𝔼 T, bodyScore sid E Y ρ g s a T false)]
  refine average_gap_le _ fun s => ?_
  rw [expect_comm]
  conv_lhs =>
    arg 1
    rhs
    rw [expect_comm]
    arg 2
    ext a
    rw [expect_comm]
  conv_lhs => arg 1; rhs; rw [expect_comm]
  exact digest sid E Y ρ g s hq

variable [Nonempty S.First]
include hq in
theorem flow_finish :
    |flow enc sid E Y ρ g h true - finish enc sid E Y ρ g h| ≤ slotError P Q := by
  unfold flow finish
  rw [redraw_final,redraw_final enc (fun s => 𝔼 p, 𝔼 T, idealScore T s h p sid E Y ρ g)]
  refine average_gap_le _ fun s => ?_
  have f (d : Odd P) (n : P.OutSalt) (p : Hidden.Masks P) (T : S.Table) :
      idealScore T {s with difference := d,finalSalt := n} h p sid E Y ρ g =
        idealScore T {s with finalSalt := n} h p sid E Y ρ g := rfl
  simp only [f,expect_const univ_nonempty]
  conv_lhs =>
    arg 1
    lhs
    arg 2
    ext d
    rw [expect_comm]
  conv_lhs => arg 1; rhs; rw [expect_comm]
  exact slot_loss sid E Y ρ g s h hq

variable (H : RowHiding P) [Disclosure S.codec] [Nonempty (PadSwap.Shift P.L)]
    (hs : SeedLaw S) (law : enc.eval = P.encLaw) (both : Passive.BothTails P H)
    {c : ℝ} (hc : 0 < c)

include hq hs law both hc in
theorem flow_bound :
    |flow enc sid E Y ρ g h false - flow enc sid E Y ρ g h true| ≤ packetError S H Q c := by
  unfold flow
  rw [redraw_body enc _ H hs,redraw_body enc (fun s => 𝔼 T, bodyScore sid E Y ρ g s h T true) H hs]
  refine average_gap_le _ fun s => ?_
  have e := packet_bound H enc sid E Y ρ g s h law both hq hc
  rw [body_open,body_open] at e
  exact e

def receiverError (S : Shape P) (H : RowHiding P) (Q : ℕ) (c : ℝ) :=
  2 * (Q * 2 / √(Fintype.card P.Salt)) + (packetError S H Q c + slotError P Q)

include hq hs law both hc in
theorem chain :
    |start enc sid E Y ρ g - (𝔼 a, finish enc sid E Y ρ g a)| ≤ receiverError S H Q c := by
  refine (abs_sub_le _ _ _).trans (add_le_add (start_flow enc sid E Y ρ g hq) ?_)
  exact avg_le fun a => (abs_sub_le _ _ _).trans (add_le_add
    (flow_bound enc sid E Y ρ g a hq H hs law both hc) (flow_finish enc sid E Y ρ g a hq))

end Transcript
end QromOT.BatchOT.Grouped.Shape.Encoding
