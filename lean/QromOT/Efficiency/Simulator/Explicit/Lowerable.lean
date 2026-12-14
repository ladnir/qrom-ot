import QromOT.Efficiency.Simulator.Explicit.Controller
import QromOT.Efficiency.Simulator.Link.LowerSender

/-! # The explicit simulator uses the same elementary basis-read sequences -/

noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 600000
namespace QromOT.BatchOT.Global.SimQPTExplicit

open Cslib Cslib.Quantum Cslib.Probability Cslib.Crypto.Protocols.UC Cslib.Crypto.Protocols.UC.Quantum
open QromOT.BatchOTq Compact AuthenticatedReceiver SessionRouting SimQPT
open HonestQPTSparse (Entry)
open CertifiedSimLower (IsLowerable satisfies_simulate)
open OracleComp (QueriesSatisfy)

variable {P : Params} {Sid : Type} [Session Sid]

theorem readTape_lowerable {ι : Type} {L R : ι → Type} {W : Type}
    (read : (x : P.Addr) → ProbOracleComp (QPorts W L R) (P.Val x))
    (h : ∀ x, QueriesSatisfy IsLowerable (read x)) (xs : List P.Addr) (t : List (Entry P)) :
    QueriesSatisfy IsLowerable (readTape read xs t) := by
  induction xs generalizing t with
  | nil => exact .pure _
  | cons x tail ih => exact (h x).bind (fun _ => ih _)

theorem sample_lowerable {ι : Type} {L R : ι → Type} {W α : Type} (a : ProbComp α) :
    QueriesSatisfy IsLowerable (ProbOracleComp.sample (spec := QPorts W L R) a) := by
  apply QueriesSatisfy.mono (ProbOracleComp.QueriesSatisfy.sample (p := fun _ => False) _)
  rintro (n | q) hn
  · trivial
  · exact hn.elim

theorem receiver_callNet_lowerable (q : RoutedNetQ 2 (BatchInput P) (ReceiverWrite.Back P)) :
    QueriesSatisfy IsLowerable (ReceiverRuntime.callNet (Sid := Sid) q) := by
  rcases q with ⟨i,p⟩ | b
  · cases p <;> exact .query trivial
  · exact .query trivial

variable (d : Defaults P) (sid : Sid)

theorem receiver_explicit_reads (x : P.Addr) : QueriesSatisfy IsLowerable (readMain d sid x) :=
  (CertifiedSimLowerReceiver.receiver_readNative sid .main _).bind fun _ => .pure _

theorem receiver_correction_lowerable (s : ReceiverCore.Memory P) (f : P.Flight5) :
    QueriesSatisfy IsLowerable (receiverCorrection d sid s f) := by
  have hc (q : Receiver.Sim.FQ P) : QueriesSatisfy IsLowerable (ReceiverRuntime.callIdeal (Sid := Sid) q) :=
    (receiver_callNet_lowerable _).bind fun _ => .pure _
  unfold receiverCorrection
  refine (hc _).bind fun st => ?_
  split
  · refine (hc _).bind fun _ => (hc _).bind fun _ => (hc _).bind fun out => ?_
    split
    · exact (readTape_lowerable (readMain d sid) (receiver_explicit_reads d sid) _ _).bind fun _ => .pure _
    · exact .pure _
  · exact .pure _

variable [Nonempty P.Offset]

theorem receiver_keys_lowerable (encS : ProbComp P.EncCoins) (s : ReceiverCore.Memory P) (K : P.Flight1) :
    QueriesSatisfy IsLowerable (receiverKeys d sid encS s K) := by
  unfold receiverKeys
  refine ((OracleComp.queriesSatisfy_map_iff _ _).mpr
    (CertifiedSimLowerReceiver.receiver_readNative sid .first _)).bind fun dig => ?_
  refine ((CertifiedSimLowerReceiver.receiver_readNative sid .challenge _).bind
    (fun _ => QueriesSatisfy.pure _)).bind fun seed => ?_
  refine (sample_lowerable _).bind fun o => ?_
  refine (readTape_lowerable (readMain d sid) (receiver_explicit_reads d sid) _ _).bind fun t => ?_
  refine (readTape_lowerable (readMain d sid) (receiver_explicit_reads d sid) _ _).bind fun u => ?_
  exact ((receiver_callNet_lowerable _).bind (fun _ => .pure _)).bind fun _ => .pure _

theorem receiver_schedule_lowerable (encS : ProbComp P.EncCoins)
    (q : ReceiverRuntime.Schedule P) (s : ReceiverRuntime.Memory P) :
    QueriesSatisfy IsLowerable (receiverSchedule d sid encS q s) := by
  unfold receiverSchedule
  cases receiverPlan q s with
  | quiet r => exact .pure _
  | keys K inbox => exact (OracleComp.queriesSatisfy_map_iff _ _).mpr (receiver_keys_lowerable d sid encS s.core K)
  | correction f5 inbox =>
    exact (OracleComp.queriesSatisfy_map_iff _ _).mpr (receiver_correction_lowerable d sid s.core f5)

end QromOT.BatchOT.Global.SimQPTExplicit
