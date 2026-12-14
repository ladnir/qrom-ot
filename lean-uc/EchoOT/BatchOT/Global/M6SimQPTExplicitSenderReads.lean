import EchoOT.BatchOT.Global.M6SimQPTExplicitSender

/-! # Canonical live setup answers for the explicit sender interpreter -/

noncomputable section
set_option backward.isDefEq.respectTransparency false
namespace EchoOT.BatchOT.Global.M6SimQPTExplicit

open Cslib Cslib.Quantum Cslib.Probability Cslib.Crypto.Protocols.UC Cslib.Crypto.Protocols.UC.Quantum
open EchoOT.BatchOT EchoOT.BatchOTq Compact CorruptSender EchoOT.BatchOTq.Sender
open M6HonestQPTSparse (Entry table)
open M6SimQPT SessionRouting AuthenticatedLayout GlobalLayout Programmable
open AuthSender (eval eval_bind eval_pure eval_sample eval_read OuterDevice)
open AuthenticatedForward (SetupState)
open ReceiverPhysicalTrigger (Size)
open ReceiverBasisRead (portAnswer_main_decode portAnswer_challenge_decode)

variable {P : Params} {Sid W Ref : Type} [Session Sid] [DecidableEq Sid]
  [Wires W] [Fintype Ref] [DecidableEq Ref] [Nonempty P.Table] [Nonempty P.Seed]

theorem sender_live_main (d : Defaults P) (sid : Sid) (k : ℕ) (e : Empty ↪ W)
    (x : P.Addr) (ot : BatchState P) (g : SetupState P Sid) (z : OuterDevice (V := W) (Ref := Ref)) :
    eval sid k e (senderMain d sid x) ot g (zeroExtend z (Size P Sid)) =
      PMF.pure (((unpack g.lookup sid).main x,ot,g),zeroExtend z (Size P Sid)) := by
  unfold senderMain
  erw [eval_bind,eval_read sid k e .main (code P.Addr x) ot g z,PMF.pure_bind]
  dsimp only
  rw [eval_pure,portAnswer_main_decode]
  rfl

theorem sender_live_seed (d : Defaults P) (sid : Sid) (k : ℕ) (e : Empty ↪ W)
    (x : FS.Digests P) (ot : BatchState P) (g : SetupState P Sid) (z : OuterDevice (V := W) (Ref := Ref)) :
    eval sid k e (senderSeed d sid x) ot g (zeroExtend z (Size P Sid)) =
      PMF.pure (((unpack g.lookup sid).challenge x,ot,g),zeroExtend z (Size P Sid)) := by
  unfold senderSeed
  erw [eval_bind,eval_read sid k e .challenge (code (FS.Digests P) x) ot g z,PMF.pure_bind]
  dsimp only
  rw [eval_pure,portAnswer_challenge_decode]
  rfl

theorem sender_live_tape (d : Defaults P) (sid : Sid) (k : ℕ) (e : Empty ↪ W)
    (xs : List P.Addr) (t : List (Entry P)) (ot : BatchState P) (g : SetupState P Sid)
    (z : OuterDevice (V := W) (Ref := Ref)) :
    eval sid k e (readTape (senderMain d sid) xs t) ot g (zeroExtend z (Size P Sid)) =
      PMF.pure ((traceValues (unpack g.lookup sid).main xs t,ot,g),zeroExtend z (Size P Sid)) := by
  induction xs generalizing t with
  | nil => exact eval_pure _ _ _ _ _ _ _
  | cons x xs ih =>
    rw [readTape,eval_bind,sender_live_main,PMF.pure_bind]
    exact ih (⟨x,(unpack g.lookup sid).main x⟩ :: t)

omit [Nonempty P.Table] [Nonempty P.Seed] in
theorem senderKeys_trace (T : P.Table) (Hb : P.BindTable) (d : P.Table)
    (ks : P.Row × ZMod 2 → P.KeyCoins) :
    let t := traceValues T (readOrder (SimSender.firstSetup (P := P))) []
    Sender.SimS.honestKeys (table d t) ks = Sender.SimS.honestKeys T ks := by
  have h : (pureTable T Hb).runFrom (readEval d (SimSender.firstSetup (P := P)) (fun _ => ∅)
      (fun U => Sender.SimS.honestKeys U ks)) () = pure (Sender.SimS.honestKeys T ks,()) := by
    apply runFrom_readEval (pureTable_answers T Hb)
    · intros; rfl
    · intro T' h₁ _
      funext i a
      exact congrArg (fun r => P.pubKey r (ks (i,a))) (h₁ _ (Finset.mem_image_of_mem _ (Finset.mem_univ i)))
  rw [pureTable_readEval] at h
  have he : readOrder (∅ : Finset P.Addr) = [] := by simp [readOrder]
  rw [he] at h
  injection h with hp
  exact congrArg Prod.fst hp

omit [Nonempty P.Table] [Nonempty P.Seed] in
theorem senderDecision_trace (T : P.Table) (Hb : P.BindTable) (d : P.Table)
    (cfg : SimConfig P) (ρ : P.Seed) (ks : P.Row → ZMod 2 → P.KeyCoins)
    (f : P.Flight4) (b : P.Row → ZMod 2) (ab : P.OutSeed) :
    let t := traceValues T (readOrder (decisionHeader ρ)) []
    let u := traceValues T (readOrder (decisionTags ((table d t).viewAt f.1.1 ρ) ρ ks f b)) t
    decisionData cfg ((table d u).viewAt f.1.1 ρ) ks f b ab =
      decisionData cfg (T.viewAt f.1.1 ρ) ks f b ab := by
  have h := runFrom_readDecision (pureTable_answers T Hb) d cfg ρ ks f b ab
  rw [pureTable_readEval] at h
  injection h with hp
  exact congrArg Prod.fst hp

omit [Nonempty P.Table] [Nonempty P.Seed] in
theorem senderPayload_trace (T : P.Table) (Hb : P.BindTable) (d : P.Table)
    (fin : Sender.SimFin P) (Y : P.Flight6) :
    let t := traceValues T (readOrder (Finset.univ.image (SimSender.outAddress Y.1 fin))) []
    simPairs ((table d t).out Y.1) fin.D fin.ystar fin.u Y.2 =
      simPairs (T.out Y.1) fin.D fin.ystar fin.u Y.2 := by
  have h : (pureTable T Hb).runFrom
      (readEval d (Finset.univ.image (SimSender.outAddress Y.1 fin)) (fun _ => ∅)
        (fun U => simPairs (U.out Y.1) fin.D fin.ystar fin.u Y.2)) () =
      pure (simPairs (T.out Y.1) fin.D fin.ystar fin.u Y.2,()) := by
    apply runFrom_readEval (pureTable_answers T Hb)
    · intros; rfl
    · intro T' h₁ _
      funext j a
      exact congrArg (Y.2 j a + ·)
        (h₁ _ (Finset.mem_image_of_mem (SimSender.outAddress Y.1 fin) (Finset.mem_univ (j,a))))
  rw [pureTable_readEval] at h
  have he : readOrder (∅ : Finset P.Addr) = [] := by simp [readOrder]
  rw [he] at h
  injection h with hp
  exact congrArg Prod.fst hp

end EchoOT.BatchOT.Global.M6SimQPTExplicit
