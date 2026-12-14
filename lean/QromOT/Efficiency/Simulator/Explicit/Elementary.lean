import QromOT.Efficiency.Simulator.Explicit.Lowerable

/-! # Lowering the remaining explicit simulator activations -/

noncomputable section
set_option backward.isDefEq.respectTransparency false
namespace QromOT.BatchOT.Global.SimQPTExplicit

open Cslib Cslib.Quantum Cslib.Probability Cslib.Crypto.Protocols.UC Cslib.Crypto.Protocols.UC.Quantum
open QromOT.BatchOTq AuthenticatedReceiver SessionRouting SimQPT
open CertifiedSimLower (IsLowerable satisfies_simulate)
open OracleComp (QueriesSatisfy)

variable {P : Params} {Sid : Type} [Session Sid]
    (d : Defaults P) (sid : Sid)

theorem sender_explicit_reads (x : P.Addr) : QueriesSatisfy IsLowerable (senderMain d sid x) :=
  (CertifiedSimLowerSender.sender_readNative sid .main _).bind fun _ => .pure _

theorem sender_first_lowerable (s : SenderRuntime.Memory P) :
    QueriesSatisfy IsLowerable (senderFirst d sid s) := by
  unfold senderFirst
  refine (readTape_lowerable (senderMain d sid) (sender_explicit_reads d sid) _ _).bind fun t => ?_
  refine ((CertifiedSimLowerSender.callNet _).bind (fun _ => .pure _)).bind fun a => ?_
  split
  · exact ((OracleComp.queriesSatisfy_map_iff _ _).mpr
      (CertifiedSimLowerSender.sender_readNative sid .first _)).bind fun _ => .pure _
  · exact .pure _

variable [Nonempty P.OutSeed]

theorem sender_draw_lowerable (cfg : QromOT.BatchOT.CorruptSender.SimConfig P)
    (dig : BitVec P.wb) (ks : P.Row → ZMod 2 → P.KeyCoins) (f : P.Flight4) :
    QueriesSatisfy IsLowerable (senderDraw d sid cfg dig ks f) := by
  unfold senderDraw
  refine (sample_lowerable _).bind fun a => (sample_lowerable _).bind fun b => ?_
  refine ((OracleComp.queriesSatisfy_map_iff _ _).mpr
    (CertifiedSimLowerSender.sender_readNative sid .bind _)).bind fun h => ?_
  refine ((CertifiedSimLowerSender.sender_readNative sid .challenge _).bind
    (fun _ => QueriesSatisfy.pure _)).bind fun seed => ?_
  refine (readTape_lowerable (senderMain d sid) (sender_explicit_reads d sid) _ _).bind fun t => ?_
  refine (readTape_lowerable (senderMain d sid) (sender_explicit_reads d sid) _ _).bind fun u => ?_
  dsimp only
  split
  · exact (sample_lowerable _).bind fun _ => .pure _
  · exact .pure _

theorem sender_recv_lowerable (cfg : QromOT.BatchOT.CorruptSender.SimConfig P)
    (s : SenderRuntime.Memory P) (m : FS.Message P) :
    QueriesSatisfy IsLowerable (senderRecv d sid cfg s m) := by
  unfold senderRecv
  split
  · refine (CertifiedSimLowerSender.callIdeal _).bind fun st => ?_
    split
    · refine (sender_draw_lowerable d sid cfg _ _ _).bind fun r => ?_
      split
      · exact (CertifiedSimLowerSender.callIdeal _).bind fun _ => .pure _
      · exact .pure _
    · exact .pure _
  · refine (readTape_lowerable (senderMain d sid) (sender_explicit_reads d sid) _ _).bind fun t => ?_
    exact (CertifiedSimLowerSender.callIdeal _).bind fun _ =>
      (CertifiedSimLowerSender.callIdeal _).bind fun _ => .pure _
  · exact .pure _

theorem sender_schedule_lowerable (cfg : QromOT.BatchOT.CorruptSender.SimConfig P)
    (q : ReceiverRuntime.Schedule P) (s : SenderRuntime.Memory P) :
    QueriesSatisfy IsLowerable (senderSchedule d sid cfg q s) := by
  cases q with
  | read => exact .pure _
  | inject i msg =>
    by_cases h : i = 0
    · simpa only [senderSchedule,h,ite_true] using sender_recv_lowerable d sid cfg _ msg
    · simp only [senderSchedule,h,ite_false]
      exact .pure _
  | deliver i =>
    by_cases h : i = 1
    · cases hp : s.phase <;> cases hm : s.fromSender <;>
        simp only [senderSchedule, h, ite_true, hp, hm] <;>
        first | exact sender_first_lowerable d sid _ | exact sender_recv_lowerable d sid cfg _ _ | exact .pure _
    · simp only [senderSchedule,h,ite_false]
      exact .pure _

variable [DecidableEq Sid] [Nonempty P.Table] [Nonempty P.Seed] [Nonempty P.Offset]
  [Nonempty P.Salt] [Nonempty P.OutSalt] [Nonempty {Δ : P.L // P.π Δ = 1}]

theorem raw_lowerable (encS : ProbComp P.EncCoins) (keyS : ProbComp P.KeyCoins)
    (cfg : QromOT.BatchOT.CorruptSender.SimConfig P) (H : Receiver.Rows.RowHiding P)
    (k : ℕ) (C : Finset (Fin 2)) (q : Control P)
    (s : ((rawController sid encS keyS cfg H d).machine k C).State) :
    QueriesSatisfy IsLowerable ((((rawController sid encS keyS cfg H d).machine k C).handle q).run s) := by
  revert s
  by_cases h₀ : C = ∅
  · rw [show (rawController sid encS keyS cfg H d).machine k C =
        (passiveCore sid encS H d).machine k C by simp [rawController,h₀]]
    intro s
    cases q with
    | inl j => exact .pure _
    | inr q =>
      apply (OracleComp.queriesSatisfy_map_iff _ _).mpr
      apply satisfies_simulate (p := fun _ => True) (fun _ => trivial) (AuthenticatedHonest.physical sid C)
      · exact fun q _ => CertifiedSimLowerController.honest_physical sid C q
      · exact (OracleComp.IsCostBounded.of_forall_cost_eq_zero (fun _ => rfl) _).of_le (by simp)
  by_cases hs : C = {0}
  · rw [show (rawController sid encS keyS cfg H d).machine k C =
        (senderCore sid keyS cfg d).machine k C by simp [rawController,hs]]
    intro s
    cases q with
    | inl j => exact .pure _
    | inr q =>
      apply (OracleComp.queriesSatisfy_map_iff _ _).mpr
      exact satisfies_simulate (fun _ => trivial) _ (CertifiedSimLowerSender.redirect sid C)
        (sender_schedule_lowerable d sid cfg q s)
  by_cases hr : C = {1}
  · rw [show (rawController sid encS keyS cfg H d).machine k C =
        (receiverCore sid encS d).machine k C by simp [rawController,hr]]
    intro s
    cases q with
    | inl j => exact .pure _
    | inr q =>
      apply (OracleComp.queriesSatisfy_map_iff _ _).mpr
      exact satisfies_simulate (fun _ => trivial) _ (CertifiedSimLowerReceiver.redirect sid C)
        (receiver_schedule_lowerable d sid encS q s)
  · rw [show (rawController sid encS keyS cfg H d).machine k C =
        (AuthenticatedBoth.relay sid).machine k C by simp [rawController,h₀,hs,hr]]
    intro s
    cases q <;> exact .pure _

theorem controller_elementary (encS : ProbComp P.EncCoins) (keyS : ProbComp P.KeyCoins)
    (cfg : QromOT.BatchOT.CorruptSender.SimConfig P) (H : Receiver.Rows.RowHiding P)
    (k : ℕ) (C : Finset (Fin 2)) (q : Control P)
    (s : ((controller sid encS keyS cfg H d).machine k C).State) :
    QueriesSatisfy IsElementaryReq ((((controller sid encS keyS cfg H d).machine k C).handle q).run s) :=
  CertifiedSimLowerController.machine_elementary _ (fun q s => raw_lowerable d sid encS keyS cfg H k C q s) q s

end QromOT.BatchOT.Global.SimQPTExplicit
