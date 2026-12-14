import QromOT.Efficiency.Sampling.PassiveView

/-! # Private reads after programming the passive challenge

This stage precedes the FS prefix. Only the setup and branch-key values are
patched here. The reader ignores the outer replay cache.
-/

noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2400000
namespace QromOT.BatchOT.Global.CertifiedProfile

open Cslib Cslib.Quantum Cslib.Crypto Cslib.Crypto.Protocols.UC Cslib.Crypto.Protocols.UC.Quantum
open Cslib.Crypto.Protocols.UC.Quantum.Computational
open QromOT.BatchOTq AuthenticatedLayout CertifiedNetworkPorts CertifiedNetworkBounds
open QromOT.BatchOT.CertifiedHash
open CertifiedSender (KeyReplyPort Implementation)
open Turing.MultiTapeTM

variable {Sid : Type} [Session Sid] [DecidableEq Sid] {F : ℕ → Params}
  {s : ℕ} (sid : Sid) (sidCode : Sid ↪ BitString s) (coords : ∀ k, Codecs (F k))

open CertifiedFixed SessionRouting

open FS AuthReceiverReplay QromOT.BatchOTq.Compact.PassiveReduction

def blankFront (P : Params) : PassiveReads.Small P :=
  ⟨none,none,.keys,none,none⟩

def privateInput (k : ℕ) (w : List Bool) (data : Writes (F k)) :=
  honestInput (S := fun _ => Sid) (b := fun _ => s)
    (fun _ => sidCode) coords (fun _ => sid) k (bankInput w) data
    (blankFront (F k)) (history (F k) Sid w)

def privateTables (k : ℕ) (w : List Bool) (data : Writes (F k)) : Sid → FixedTables.Tables (F k) :=
  fun _ => honestPhaseTables (passiveTables sid sidCode coords k w sid) data (blankFront (F k))

theorem privateReader_eq (k : ℕ) (w : List Bool) (data : Writes (F k)) (x : Key (F k)) :
    tableReader sid sidCode coords (privateInput sid sidCode coords k w data)
      (List.ofFn (encodeAddress sid x)) =
    List.ofFn (encodeAnswer (Sid := Sid) x
      (readTables (privateTables sid sidCode coords k w data) (sid,x))) := by
  let g := CertifiedHash.lookup (S := fun _ => Sid) (s := fun _ => s)
    (fun _ => sidCode) coords (fun _ => sid) k (bankInput w)
  have ht : ∀ y, g (sid,y) = readTables (fun _ : Sid => unpack g sid) (sid,y) := by
    rintro ⟨u,y⟩
    cases u <;> rfl
  have hf : ∀ j, j ≠ sid → ∀ y, g (j,y) = readTables (unpack g) (j,y) := by
    intros
    rw [read_unpack]
  have h := congrFun (honestPatch_correct sid g (unpack g sid) (unpack g) ht hf data
    (blankFront (F k))) (encodeAddress sid x)
  rw [← answer_native] at h
  simp only [Quantum.ProgrammableRO.State.answer,CompressedOracle.typedTableAnswer,
    decodeAddress_encode,Quantum.ProgrammableRO.State.lookup,ProgrammableRO.empty,Option.getD_none] at h
  let raw := initialAnswer sidCode coords sid k w
  let patch := honestPatch sid raw data (blankFront (F k))
  have e : replayReply (Sid := fun _ => Sid) (s := fun _ => s)
      (fun _ => sidCode) coords (fun _ => sid) ((k,bankInput w),CertifiedReplay.frame patch) =
      answer raw patch := by
    funext a
    unfold replayReply replayWord
    rw [overlayEval_frame]
    rfl
  change List.ofFn (replayReply (Sid := fun _ => Sid) (s := fun _ => s)
    (fun _ => sidCode) coords (fun _ => sid) ((k,bankInput w),CertifiedReplay.frame patch)
      (encodeAddress sid x)) = _
  rw [e]
  unfold patch raw initialAnswer
  rw [native_lookup]
  erw [h]
  rcases x with ⟨u,y⟩
  cases u <;> simp only [readTables,honestWarmTables,Function.update_self] <;> rfl

end QromOT.BatchOT.Global.CertifiedProfile
