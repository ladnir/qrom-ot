import QromOT.Efficiency.Sampling.HonestInput
import QromOT.Efficiency.Sampling.SenderGlobal

/-! # Private corrections implement the sender test tables for every header -/

noncomputable section
namespace QromOT.BatchOT.Global.CertifiedFixed
open Cslib Cslib.Quantum Cslib.Crypto Cslib.Crypto.Protocols.UC Cslib.Crypto.Protocols.UC.Quantum
open QromOT.BatchOTq QromOT.BatchOT.FS QromOT.BatchOT.FS.KeyMemory
open AuthenticatedLayout AuthReceiverReplay SessionRouting CertifiedHash
open AuthReceiverReplayCaller (LocalL LocalR)
open Cslib.Crypto.Protocols.UC.GlobalPort (Stamped Caller)
open Cslib.Crypto.Protocols.UC.ProgrammableRO (Position Writes)

set_option backward.isDefEq.respectTransparency false

variable {P : Params} {Sid : Type} [Session Sid] [DecidableEq Sid] {s : ℕ}

open Compact

omit [Session Sid] in
theorem rawPatched_lookup (g : ForeignSeed.Bank P Sid) (sid : Sid)
    (ch : CorruptSender.Lattice.Challenge P) (d : Coins P) :
    (patched ⟨g, ProgrammableRO.empty⟩ sid d ch).lookup =
      readTables (Function.update (unpack g) sid
        {unpack g sid with main := d.table ch (unpack g sid).main}) := by
  funext ⟨j,x⟩
  unfold patched
  rw [Quantum.ProgrammableRO.State.lookup_program,Quantum.ProgrammableRO.State.lookup_program]
  have hbase : (Quantum.ProgrammableRO.State.mk g ProgrammableRO.empty).lookup = g := rfl
  rw [hbase]
  by_cases hj : j = sid
  · subst j
    rw [ite_eq_left rfl,ite_eq_left rfl]
    rcases x with ⟨u,x⟩
    cases u with
    | main =>
      rw [firstWrites,AuthSender.write_main,setupWrites_main]
      simp only [readTables,unpack,Function.update_self,Coins.table_eq,Coins.write,activeWrite]
      cases firstWrite (firstFlight d.n) (firstPads d.n)
        (fun i a => if a = d.b i then P.pubKey (ch i).1 (d.kc i) else (ch i).2) x <;> rfl
    | _ =>
      rw [firstWrites, AuthSender.write_other _ _ _ _ (by intro e; cases e),
        setupWrites_miss _ _ _ (by intro i e; cases e)]
      simp [readTables,unpack]
  · rw [ite_eq_right hj,ite_eq_right hj]
    rcases x with ⟨u,x⟩
    cases u <;> simp [readTables,Function.update_of_ne hj,unpack]

theorem rawPatch_answer (g : ForeignSeed.Bank P Sid) (sid : Sid)
    (ch : CorruptSender.Lattice.Challenge P) (d : Coins P) :
    let base := bankAnswer (P := P) (Sid := Sid) ⟨g,ProgrammableRO.empty⟩
    answer base (targetPatch sid base ch d) =
      Programmable.answer (GlobalLayout.layout P Sid)
        {tables := Function.update (unpack g) sid
          {unpack g sid with main := d.table ch (unpack g sid).main}} := by
  let b : Bank P Sid := ⟨g,ProgrammableRO.empty⟩
  have h := answer_program _ _ _ sid (setupWrites ch (setupRows P)) (agrees_empty sid b).2
  rw [List.append_nil] at h
  have h' := answer_program _ _ _ sid (firstWrites d ch) h
  dsimp only
  rw [targetPatch,h']
  change bankAnswer (patched b sid d ch) = _
  rw [← answer_native]
  unfold bankAnswer Quantum.ProgrammableRO.State.answer
  rw [rawPatched_lookup]
  rfl

variable {X : Type} {F : X → Params} {S : X → Type} [∀ p, Session (S p)] [∀ p, DecidableEq (S p)]
  {b : X → ℕ} (code : ∀ p, S p ↪ BitString (b p)) (C : ∀ p, Codecs (F p)) (sid : ∀ p, S p)

theorem senderReplay_correct (p : X) (a : Header (F p)) (d : Coins (F p)) :
    let patch := targetPatch (sid p) (nativeReply code C sid (p,a.1)) a.2 d
    replayReply code C sid ((p,a.1),CertifiedReplay.frame patch) =
      Programmable.answer (GlobalLayout.layout (F p) (S p))
        {tables := deckTables (code := code) (C := C) (sid := sid) p a d} := by
  intro patch
  funext u
  unfold replayReply replayWord
  rw [overlayEval_frame]
  change answer (nativeReply code C sid (p,a.1)) patch u = _
  unfold patch
  rw [native_lookup,rawPatch_answer]
  rfl

end QromOT.BatchOT.Global.CertifiedFixed
