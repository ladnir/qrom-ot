import QromOT.Efficiency.Simulator.Link.LowerController

noncomputable section
set_option backward.isDefEq.respectTransparency false
namespace QromOT.BatchOT.Global.CertifiedSimLowerReceiver

open Cslib Cslib.Quantum Cslib.Crypto.Protocols.UC Cslib.Crypto.Protocols.UC.Quantum RoutedOracle
open QromOT.BatchOTq Compact SessionRouting Programmable
open CertifiedSimLower CertifiedSimLowerController
open OracleComp (QueriesSatisfy)

def NoDevice {W ι : Type} {L : ι → Type} : ℕ ⊕ (QOp W ⊕ (Σ i, L i ↪ W)) → Prop
  | .inr (.inl _) => False
  | _ => True

variable {P : Params} {V : Type}

theorem readList_noDevice (l : List P.Addr) (t : P.Table) :
    QueriesSatisfy NoDevice (readList (V := V) l t) := by
  induction l generalizing t with
  | nil => exact .pure _
  | cons x l ih =>
    apply QueriesSatisfy.bind
    · exact .query trivial
    · exact fun _ => ih _

theorem readEval_noDevice {α : Type} (t : P.Table) (S : Finset P.Addr)
    (U : P.Table → Finset P.Addr) (g : P.Table → α) :
    QueriesSatisfy NoDevice (readEval (V := V) t S U g) :=
  (readList_noDevice (readOrder S) t).bind fun t' =>
    (readList_noDevice (readOrder (U t')) t').bind fun _ => .pure _

theorem core_oracle (q : QOp V ⊕ (Σ g, RO.lend P g ↪ V)) (hq : NoDevice (.inr q)) :
    QueriesSatisfy NoDevice (ReceiverCore.oracle q) := by
  rcases q with _ | ⟨q,e⟩
  · exact hq.elim
  · cases q <;> exact .query trivial

variable [Nonempty P.Table] [Nonempty P.Offset]

theorem send_noDevice (encS : ProbComp P.EncCoins) (mem : ReceiverCore.Memory P) (msg : Flight P) :
    QueriesSatisfy NoDevice (ReceiverCore.send (V := V) encS mem msg) := by
  unfold ReceiverCore.send
  split
  · exact .pure _
  · apply QueriesSatisfy.bind
    · apply QueriesSatisfy.mono (ProbOracleComp.QueriesSatisfy.sample (p := fun _ => False) _)
      rintro (n | q) hn
      · trivial
      · exact hn.elim
    intro _
    apply QueriesSatisfy.bind
    · apply satisfies_simulate (fun _ => trivial) ReceiverCore.oracle core_oracle
      exact readEval_noDevice _ _ _ _
    exact fun _ => .pure _
  · apply QueriesSatisfy.bind
    · exact .query trivial
    intro st
    split
    · apply QueriesSatisfy.bind
      · exact .query trivial
      intro _
      apply QueriesSatisfy.bind
      · exact .query trivial
      intro _
      apply QueriesSatisfy.bind
      · exact .query trivial
      intro u
      split
      · apply QueriesSatisfy.bind
        · apply satisfies_simulate (fun _ => trivial) ReceiverCore.oracle core_oracle
          exact readEval_noDevice _ _ _ _
        exact fun _ => .pure _
      · exact .pure _
    · exact .pure _
  · exact .pure _

variable {Sid : Type} [Session Sid] [DecidableEq Sid]
  [Nonempty P.Seed] [Nonempty P.Salt] [Nonempty P.OutSalt]

omit [DecidableEq Sid] [Nonempty P.Table] [Nonempty P.Offset] [Nonempty P.Seed]
  [Nonempty P.Salt] [Nonempty P.OutSalt] in
theorem receiver_readNative (sid : Sid) (g : HashPort) (x : Word (g.inputBits P)) :
    QueriesSatisfy IsLowerable (ReceiverRuntime.readNative sid g x) :=
  (OracleComp.queriesSatisfy_map_iff _ _).mpr (readPublic_lowerable _ _)

omit [DecidableEq Sid] [Nonempty P.Offset] [Nonempty P.Seed]
  [Nonempty P.Salt] [Nonempty P.OutSalt] in
theorem coreInterpret (sid : Sid) (q : QOp Empty ⊕ (Σ g, ReceiverCore.Lend P g ↪ Empty))
    (hq : NoDevice (.inr q)) : QueriesSatisfy IsLowerable (ReceiverRuntime.coreInterpret sid q) := by
  rcases q with _ | ⟨j | ((_ | x) | (_ | x)),e⟩
  · exact hq.elim
  · apply QueriesSatisfy.bind
    · rcases j with ⟨i,p⟩ | b
      · cases p <;> exact .query trivial
      · exact .query trivial
    exact fun _ => .pure _
  · exact .pure _
  · exact (receiver_readNative sid .main _).bind fun _ => .pure _
  · exact .pure _
  · exact (OracleComp.queriesSatisfy_map_iff _ _).mpr (receiver_readNative sid .bind _)

omit [DecidableEq Sid] [Nonempty P.Salt] [Nonempty P.OutSalt] in
theorem process (sid : Sid) (encS : ProbComp P.EncCoins) (m : ReceiverCore.Memory P) (msg : FS.Message P) :
    QueriesSatisfy IsLowerable (ReceiverRuntime.process sid encS m msg) := by
  have snd (mem : ReceiverCore.Memory P) (f : Flight P) :
      QueriesSatisfy IsLowerable (ProbOracleComp.simulate (ReceiverRuntime.coreInterpret sid)
        (ReceiverCore.send encS {mem with rOut := some f} f)) :=
    satisfies_simulate (fun _ => trivial) _ (coreInterpret sid) (send_noDevice _ _ _)
  unfold ReceiverRuntime.process
  apply QueriesSatisfy.bind
  · exact snd _ _
  rintro ⟨r,m⟩
  dsimp only
  split
  · apply QueriesSatisfy.bind
    · exact (OracleComp.queriesSatisfy_map_iff _ _).mpr (receiver_readNative sid .first _)
    intro d
    apply QueriesSatisfy.bind
    · exact (receiver_readNative sid .challenge _).bind fun _ => .pure _
    intro ρ
    apply QueriesSatisfy.bind
    · exact snd _ _
    rintro ⟨out,t⟩
    rcases out with _ | f
    · exact .pure _
    cases f <;> try exact .pure _
    simp only [ReceiverWriteSource.installThenRelease]
    split
    · exact .pure _
    · apply QueriesSatisfy.bind
      · apply QueriesSatisfy.bind
        · exact .query trivial
        · exact fun _ => .pure _
      intro ok
      cases ok <;> exact .pure _
  · exact .pure _

omit [DecidableEq Sid] [Nonempty P.Salt] [Nonempty P.OutSalt] in
theorem step (sid : Sid) (encS : ProbComp P.EncCoins)
    (q : ReceiverRuntime.Schedule P) (m : ReceiverRuntime.Memory P) :
    QueriesSatisfy IsLowerable (ReceiverRuntime.step sid encS q m) := by
  cases q with
  | read => exact .pure _
  | inject i msg =>
    by_cases hi : i = 1
    · simpa only [ReceiverRuntime.step, hi, ite_true] using
        (OracleComp.queriesSatisfy_map_iff _ _).mpr (process sid encS m.core msg)
    · simp only [ReceiverRuntime.step, hi, ite_false]
      exact .pure _
  | deliver i =>
    by_cases hi : i = 0
    · cases hm : m.inbox with
      | none => simp only [ReceiverRuntime.step, hi, ite_true, hm]; exact .pure _
      | some msg =>
        simpa only [ReceiverRuntime.step, hi, ite_true, hm] using
          (OracleComp.queriesSatisfy_map_iff _ _).mpr (process sid encS m.core msg)
    · simp only [ReceiverRuntime.step, hi, ite_false]
      exact .pure _

omit [DecidableEq Sid] [Nonempty P.Table] [Nonempty P.Offset] [Nonempty P.Seed]
  [Nonempty P.Salt] [Nonempty P.OutSalt] in
theorem redirect (sid : Sid) (C : Finset (Fin 2))
    (q : QOp (ReceiverRuntime.W P Sid) ⊕ (Σ g,
      Sum.elim (ReceiverRuntime.NetworkL P)
        (Programmable.PublicLend (AuthenticatedForward.AddrBits P Sid)
          (AuthenticatedForward.ReplyBits P)) g ↪ ReceiverRuntime.W P Sid))
    (hq : IsLowerable (.inr q)) :
    QueriesSatisfy IsLowerable (AuthenticatedForward.redirect sid C q) := by
  rcases q with ⟨n,e,a⟩ | ⟨(_ | _ | _) | (_ | _),e⟩
  · cases a <;> exact .query hq
  · exact .query trivial
  · exact .query trivial
  · unfold AuthenticatedForward.redirect
    split
    · exact .query trivial
    · exact .pure _
  · exact .query trivial

theorem lowerable (sid : Sid) (encS : ProbComp P.EncCoins) (k : ℕ) (C : Finset (Fin 2))
    (q : AuthenticatedReceiver.Control P) (s : ((AuthenticatedReceiver.core sid encS).machine k C).State) :
    QueriesSatisfy IsLowerable ((((AuthenticatedReceiver.core sid encS).machine k C).handle q).run s) := by
  rcases q with j | q
  · exact .pure _
  · apply (OracleComp.queriesSatisfy_map_iff _ _).mpr
    exact satisfies_simulate (fun _ => trivial) _ (redirect sid C) (step sid encS q s)

end QromOT.BatchOT.Global.CertifiedSimLowerReceiver
