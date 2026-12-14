import QromOT.Efficiency.Simulator.Link.LowerReceiver

noncomputable section
set_option backward.isDefEq.respectTransparency false
namespace QromOT.BatchOT.Global.CertifiedSimLowerSender

open Cslib Cslib.Quantum Cslib.Crypto.Protocols.UC Cslib.Crypto.Protocols.UC.Quantum RoutedOracle
open QromOT.BatchOTq Sender Compact SessionRouting Programmable
open QromOT.BatchOT.CorruptSender
open CertifiedSimLower CertifiedSimLowerController
open CertifiedSimLowerReceiver (NoDevice)
open OracleComp (QueriesSatisfy)

variable {P : Params} {V : Type}

def OnlyRead : ℕ ⊕ (QOp V ⊕ (Σ g, RO.lend P g ↪ V)) → Prop
  | .inl _ | .inr (.inr ⟨.mainRead _,_⟩) => True
  | _ => False

theorem readList_onlyRead (l : List P.Addr) (t : P.Table) :
    QueriesSatisfy OnlyRead (readList (V := V) l t) := by
  induction l generalizing t with
  | nil => exact .pure _
  | cons x l ih =>
    apply QueriesSatisfy.bind
    · exact .query trivial
    · exact fun _ => ih _

theorem readEval_onlyRead {α : Type} (t : P.Table) (S : Finset P.Addr)
    (U : P.Table → Finset P.Addr) (g : P.Table → α) :
    QueriesSatisfy OnlyRead (readEval (V := V) t S U g) :=
  (readList_onlyRead (readOrder S) t).bind fun t' =>
    (readList_onlyRead (readOrder (U t')) t').bind fun _ => .pure _

theorem keyCore {α : Type} (w : FS.KeyMemory.Write P)
    (p : ProbOracleComp (ROPorts P V) α) (hp : QueriesSatisfy OnlyRead p) :
    QueriesSatisfy NoDevice (ProbOracleComp.simulate (FS.KeyMemory.core w) p) := by
  apply satisfies_simulate (fun _ => trivial) _ _ hp
  rintro (op | ⟨q,e⟩) hq
  · exact hq.elim
  · cases q with
    | mainRead x =>
      cases hw : w x <;> simp only [FS.KeyMemory.core, hw] <;> first | exact .pure _ | exact .query trivial
    | bindRead | mainQuery | bindQuery => exact hq.elim

theorem sample_noDevice {α : Type} (p : ProbComp α) :
    QueriesSatisfy NoDevice (ProbOracleComp.sample (spec := FS.KeyMemory.FourPorts P V) p) := by
  apply QueriesSatisfy.mono (ProbOracleComp.QueriesSatisfy.sample (p := fun _ => False) _)
  rintro (n | q) hn
  · trivial
  · exact hn.elim

variable [Nonempty P.Table] [Nonempty P.Seed] [Nonempty P.OutSeed]

omit [Nonempty P.Seed] [Nonempty P.OutSeed] in
theorem payload (w : FS.KeyMemory.Write P) (fin : SimFin P) (y : P.Flight6) :
    QueriesSatisfy NoDevice (FS.SenderReads.payloadQ (V := V) w fin y) :=
  keyCore w _ (readEval_onlyRead _ _ _ _)

omit [Nonempty P.Seed] in
theorem draw (w : FS.KeyMemory.Write P) (cfg : SimConfig P) (d : BitVec P.wb)
    (k : P.Row → ZMod 2 → P.KeyCoins) (f : P.Flight4) :
    QueriesSatisfy NoDevice (FS.SenderReads.drawQ (V := V) w cfg d k f) := by
  unfold FS.SenderReads.drawQ
  refine (sample_noDevice _).bind fun ab => (sample_noDevice _).bind fun b => ?_
  apply QueriesSatisfy.bind
  · exact .query trivial
  intro h
  apply QueriesSatisfy.bind
  · exact .query trivial
  intro ρ
  apply QueriesSatisfy.bind
  · exact keyCore _ _ (readEval_onlyRead _ _ _ _)
  intro v
  split
  · exact (sample_noDevice _).bind fun _ => .pure _
  · exact .pure _

variable {Sid : Type} [Session Sid]

omit [Nonempty P.Table] [Nonempty P.Seed] [Nonempty P.OutSeed] in
theorem sender_readNative (sid : Sid) (g : HashPort) (x : Word (g.inputBits P)) :
    QueriesSatisfy IsLowerable (SenderRuntime.readNative sid g x) :=
  (OracleComp.queriesSatisfy_map_iff _ _).mpr (readPublic_lowerable _ _)

omit [Nonempty P.OutSeed] in
theorem interpret (sid : Sid)
    (q : QOp Empty ⊕ (Σ i, FS.KeyMemory.FourL P i ↪ Empty)) (hq : NoDevice (.inr q)) :
    QueriesSatisfy IsLowerable (SenderRuntime.interpret (P := P) sid q) := by
  rcases q with _ | ⟨((_ | x) | (_ | x)) | ((_ | x) | (_ | x)),e⟩
  · exact hq.elim
  · exact .pure _
  · exact (sender_readNative sid .main _).bind fun _ => .pure _
  · exact .pure _
  · exact (OracleComp.queriesSatisfy_map_iff _ _).mpr (sender_readNative sid .bind _)
  · exact .pure _
  · exact (OracleComp.queriesSatisfy_map_iff _ _).mpr (sender_readNative sid .first _)
  · exact .pure _
  · exact (sender_readNative sid .challenge _).bind fun _ => .pure _

omit [Nonempty P.Table] [Nonempty P.Seed] [Nonempty P.OutSeed] in
theorem callNet (q : RoutedNetQ 2 (BatchInput P) (OTEndpoint.Back P)) :
    QueriesSatisfy IsLowerable (SenderRuntime.callNet (Sid := Sid) q) := by
  rcases q with ⟨i,p⟩ | b
  · cases p <;> exact .query trivial
  · exact .query trivial

omit [Nonempty P.Table] [Nonempty P.Seed] [Nonempty P.OutSeed] in
theorem callIdeal (q : Receiver.Sim.FQ P) :
    QueriesSatisfy IsLowerable (SenderRuntime.callIdeal (Sid := Sid) q) :=
  (callNet _).bind fun _ => .pure _

omit [Nonempty P.OutSeed] in
theorem first (sid : Sid) (s : SenderRuntime.Memory P) :
    QueriesSatisfy IsLowerable (SenderRuntime.first sid s) := by
  unfold SenderRuntime.first
  apply QueriesSatisfy.bind
  · exact satisfies_simulate (fun _ => trivial) _ (interpret sid)
      (keyCore _ _ (readEval_onlyRead _ _ _ _))
  intro keys
  apply QueriesSatisfy.bind
  · exact (callNet _).bind fun _ => .pure _
  intro installed
  split
  · exact ((OracleComp.queriesSatisfy_map_iff _ _).mpr (sender_readNative sid .first _)).bind
      (fun _ => .pure _)
  · exact .pure _

theorem recv (sid : Sid) (cfg : SimConfig P) (s : SenderRuntime.Memory P) (m : FS.Message P) :
    QueriesSatisfy IsLowerable (SenderRuntime.recv sid cfg s m) := by
  unfold SenderRuntime.recv
  split
  · apply QueriesSatisfy.bind
    · exact callIdeal _
    intro st
    split
    · apply QueriesSatisfy.bind
      · exact satisfies_simulate (fun _ => trivial) _ (interpret sid) (draw _ _ _ _ _)
      intro r
      split
      · exact (callIdeal _).bind fun _ => .pure _
      · exact .pure _
    · exact .pure _
  · apply QueriesSatisfy.bind
    · exact satisfies_simulate (fun _ => trivial) _ (interpret sid) (payload _ _ _)
    intro v
    exact (callIdeal _).bind fun _ => (callIdeal _).bind fun _ => .pure _
  · exact .pure _

theorem step (sid : Sid) (cfg : SimConfig P) (q : ReceiverRuntime.Schedule P) (s : SenderRuntime.Memory P) :
    QueriesSatisfy IsLowerable (SenderRuntime.step sid cfg q s) := by
  cases q with
  | read => exact .pure _
  | inject i msg =>
    by_cases h : i = 0
    · simpa only [SenderRuntime.step, h, ite_true] using
        recv sid cfg {s with fromSender := some msg} msg
    · simp only [SenderRuntime.step, h, ite_false]
      exact .pure _
  | deliver i =>
    by_cases h : i = 1
    · cases hph : s.phase <;> cases hmsg : s.fromSender <;>
        simp only [SenderRuntime.step, h, ite_true, hph, hmsg] <;>
        first | exact first sid _ | exact recv sid cfg _ _ | exact .pure _
    · simp only [SenderRuntime.step, h, ite_false]
      exact .pure _

omit [Nonempty P.Table] [Nonempty P.Seed] [Nonempty P.OutSeed] in
theorem redirect (sid : Sid) (C : Finset (Fin 2))
    (q : QOp (ReceiverRuntime.W P Sid) ⊕ (Σ g,
      Sum.elim (SenderRuntime.NetworkL P)
        (Programmable.PublicLend (GlobalLayout.addressBits P Sid)
          (GlobalLayout.answerBits P)) g ↪ ReceiverRuntime.W P Sid))
    (hq : IsLowerable (.inr q)) :
    QueriesSatisfy IsLowerable (AuthSender.redirect sid C q) := by
  rcases q with ⟨n,e,a⟩ | ⟨(_ | _ | _) | (_ | _),e⟩
  · cases a <;> exact .query hq
  · exact .query trivial
  · exact .query trivial
  · simp only [AuthSender.redirect]
    split
    · exact .query trivial
    · exact .pure _
  · exact .query trivial

theorem lowerable (sid : Sid) (keyS : ProbComp P.KeyCoins) (cfg : SimConfig P)
    (k : ℕ) (C : Finset (Fin 2)) (q : AuthenticatedReceiver.Control P)
    (s : ((AuthSender.core sid keyS cfg).machine k C).State) :
    QueriesSatisfy IsLowerable ((((AuthSender.core sid keyS cfg).machine k C).handle q).run s) := by
  rcases q with j | q
  · exact .pure _
  · apply (OracleComp.queriesSatisfy_map_iff _ _).mpr
    exact satisfies_simulate (fun _ => trivial) _ (redirect sid C) (step sid cfg q s)

end QromOT.BatchOT.Global.CertifiedSimLowerSender
