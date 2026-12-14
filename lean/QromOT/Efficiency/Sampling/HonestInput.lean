import QromOT.Efficiency.Sampling.HonestPatch

/-! # Compiling the two overlays in the passive reduction -/
noncomputable section
namespace QromOT.BatchOT.Global.CertifiedFixed
open Cslib Cslib.Quantum Cslib.Crypto.Protocols.UC Cslib.Crypto.Protocols.UC.Quantum
open QromOT.BatchOTq QromOT.BatchOT.FS Compact
open AuthenticatedLayout AuthReceiverReplay SessionRouting CertifiedHash Turing.MultiTapeTM
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 900000

variable {P : Params} {Sid : Type} [Session Sid] [DecidableEq Sid]

theorem honestPatch_correct (sid : Sid) (g : ForeignSeed.Bank P Sid)
    (base : FixedTables.Tables P) (foreign : Sid → FixedTables.Tables P)
    (ht : ∀ x, g (sid,x) = readTables (fun _ : Sid => base) (sid,x))
    (hf : ∀ j, j ≠ sid → ∀ x, g (j,x) = readTables foreign (j,x))
    (w : PassiveReduction.Writes P) (v : PassiveReads.Small P) :
    let raw := bankAnswer (P := P) (Sid := Sid) ⟨g,ProgrammableRO.empty⟩
    answer raw (honestPatch sid raw w v) =
      Programmable.answer (GlobalLayout.layout P Sid) {tables := honestWarmTables sid base foreign w v} := by
  let b : Bank P Sid := ⟨g,ProgrammableRO.empty⟩
  have h := answer_program _ _ _ sid (setupWrites w.ch (setupRows P)) (agrees_empty sid b).2
  rw [List.append_nil] at h
  have h' := answer_program _ _ _ sid (passiveFirst w) h
  have h'' := answer_program _ _ _ sid (seedWrites v.hashes) h'
  change answer (bankAnswer b) (honestPatch sid (bankAnswer b) w v) = _
  rw [honestPatch,h'']
  change bankAnswer (honestPatched b sid w v) = _
  rw [← answer_native]
  unfold bankAnswer Quantum.ProgrammableRO.State.answer
  rw [honestPatched_lookup _ _ _ _ ht hf]
  rfl

variable {X : Type} {F : X → Params} {S : X → Type} [∀ p, Session (S p)] [∀ p, DecidableEq (S p)]
  {b : X → ℕ} (code : ∀ p, S p ↪ BitString (b p)) (C : ∀ p, Codecs (F p)) (sid : ∀ p, S p)

/-- The descriptor interpreter also covers address words outside the typed image. -/
theorem native_lookup (p : X) (ds : List QueryData) :
    nativeReply code C sid (p,ds) = bankAnswer (P := F p) (Sid := S p)
      ⟨lookup code C sid p ds,ProgrammableRO.empty⟩ := by
  funext u
  cases h : decodeAddress u with
  | none =>
    funext j
    simp [nativeReply,routedEval,routeWords,BitString.ofList_ofFn,nativeRoute,h,
      bankAnswer,Quantum.ProgrammableRO.State.answer,CompressedOracle.typedTableAnswer]
  | some q =>
    rcases q with ⟨j,x⟩
    unfold bankAnswer
    rw [Quantum.ProgrammableRO.State.answer_some _ _ h]
    change _ = encodeAnswer (Sid := S p) x (lookup code C sid p ds (j,x))
    rw [← encoded_lookup]
    funext i
    simp only [nativeReply,routedEval,routeWords,encodeWords,BitString.ofList_ofFn,
      nativeRoute,nativeEncode,h,decodeAddress_encode]

def honestInput (p : X) (ds : List QueryData) (w : PassiveReduction.Writes (F p))
    (v : PassiveReads.Small (F p)) (r : Cache (F p) (S p)) : DoubleParameters X :=
  (((p,ds),CertifiedReplay.frame (honestPatch (sid p) (nativeReply code C sid (p,ds)) w v)),
    CertifiedReplay.frame r)

theorem honestInput_correct (p : X) (ds : List QueryData)
    (base : FixedTables.Tables (F p)) (foreign : S p → FixedTables.Tables (F p))
    (ht : ∀ x, lookup code C sid p ds (sid p,x) = readTables (fun _ : S p => base) (sid p,x))
    (hf : ∀ j, j ≠ sid p → ∀ x, lookup code C sid p ds (j,x) = readTables foreign (j,x))
    (w : PassiveReduction.Writes (F p)) (v : PassiveReads.Small (F p)) (r : Cache (F p) (S p)) :
    doubleReply code C sid (honestInput code C sid p ds w v r) =
      honestWarmAnswer (sid p) base foreign w v r := by
  funext u
  let d := honestPatch (sid p) (nativeReply code C sid (p,ds)) w v
  have h : replayReply code C sid ((p,ds),CertifiedReplay.frame d) u =
      Programmable.answer (GlobalLayout.layout (F p) (S p))
        {tables := honestWarmTables (sid p) base foreign w v} u := by
    unfold replayReply replayWord
    rw [overlayEval_frame]
    change answer (nativeReply code C sid (p,ds)) d u = _
    unfold d
    rw [native_lookup,honestPatch_correct _ _ _ _ ht hf]
  unfold doubleReply
  erw [overlayEval_frame r u]
  exact congrArg (fun y => (r.lookup u).getD 0 + y) h

end QromOT.BatchOT.Global.CertifiedFixed
