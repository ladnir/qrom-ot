import QromOT.Efficiency.Sampling.HonestBank

/-! # Sparse correction for a passive reduction

The passive prefix makes four first-message writes and a setup write per
row. At most one further correction covers the cached Fiat–Shamir seed.
-/
noncomputable section
namespace QromOT.BatchOT.Global.CertifiedFixed
open Cslib Cslib.Quantum Cslib.Crypto.Protocols.UC Cslib.Crypto.Protocols.UC.Quantum
open QromOT.BatchOTq QromOT.BatchOT.FS Compact
open AuthenticatedLayout AuthReceiverReplay SessionRouting CertifiedHash
open Cslib.Crypto.Protocols.UC.GlobalPort (Caller)
open Cslib.Crypto.Protocols.UC.ProgrammableRO (Position Writes)
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 700000

variable {P : Params} {Sid : Type} [Session Sid] [DecidableEq Sid]

def passiveFirst (w : PassiveReduction.Writes P) :=
  AuthSender.write (firstFlight w.n) (firstPads w.n)
    (QromOT.BatchOTq.Passive.Key.selKeys w.b (fun i => (w.ch i).2) w.K)

def seedWrites (p : ChallengePatch.Patch P) : Writes (Value (P := P)) :=
  match p with
  | none => []
  | some (x,v) => [⟨(⟨.challenge,x⟩ : Key P),v⟩]

theorem seedWrites_hit (p : ChallengePatch.Patch P) (x : Digests P) :
    (seedWrites p).dlookup (⟨.challenge,x⟩ : Key P) = ChallengePatch.write p x := by
  rcases p with _ | ⟨a,v⟩
  · rfl
  by_cases h : x = a
  · subst x
    simp [seedWrites,ChallengePatch.write]
  · have hn : (⟨.challenge,x⟩ : Key P) ≠ ⟨.challenge,a⟩ :=
      fun e => h (Sigma.mk.inj_iff.mp e).2.eq
    rw [seedWrites,List.dlookup_cons_ne _ _ hn]
    simp [ChallengePatch.write,h]

theorem seedWrites_miss (p : ChallengePatch.Patch P) (x : Key P) (h : x.1 ≠ .challenge) :
    (seedWrites p).dlookup x = none := by
  rcases p with _ | ⟨a,v⟩
  · rfl
  rw [seedWrites,List.dlookup_cons_ne _ _ (fun e => h (congrArg Sigma.fst e))]
  rfl

def honestPatch (sid : Sid) (raw : Word (A P Sid) → Word (B P))
    (w : PassiveReduction.Writes P) (v : PassiveReads.Small P) : Cache P Sid :=
  deltaBatch raw sid (seedWrites v.hashes) ++
    (deltaBatch raw sid (passiveFirst w) ++ deltaBatch raw sid (setupWrites w.ch (setupRows P)))

omit [DecidableEq Sid] in
theorem honestPatch_length (sid : Sid) (raw : Word (A P Sid) → Word (B P))
    (w : PassiveReduction.Writes P) (v : PassiveReads.Small P) :
    (honestPatch sid raw w v).length ≤ 5 * Fintype.card P.Row + 1 := by
  have h : (seedWrites v.hashes).length ≤ 1 := by
    cases v.hashes <;> simp [seedWrites]
  simp only [honestPatch,List.length_append,deltaBatch,List.length_map,passiveFirst,
    AuthSender.write_length,setupWrites,setupRows,List.length_finRange]
  omega

def honestPatched (g : Bank P Sid) (sid : Sid) (w : PassiveReduction.Writes P)
    (v : PassiveReads.Small P) : Bank P Sid :=
  let c := Caller.component (⟨sid,none⟩ : Position Sid 2)
  (((g.program c (setupWrites w.ch (setupRows P))).2.program c (passiveFirst w)).2.program c
    (seedWrites v.hashes)).2

omit [Session Sid] in
theorem honestPatched_lookup (sid : Sid) (g : ForeignSeed.Bank P Sid)
    (base : FixedTables.Tables P) (foreign : Sid → FixedTables.Tables P)
    (ht : ∀ x, g (sid,x) = readTables (fun _ : Sid => base) (sid,x))
    (hf : ∀ j, j ≠ sid → ∀ x, g (j,x) = readTables foreign (j,x))
    (w : PassiveReduction.Writes P) (v : PassiveReads.Small P) :
    (honestPatched ⟨g,ProgrammableRO.empty⟩ sid w v).lookup =
      readTables (honestWarmTables sid base foreign w v) := by
  funext ⟨j,x⟩
  unfold honestPatched
  rw [Quantum.ProgrammableRO.State.lookup_program,Quantum.ProgrammableRO.State.lookup_program,
    Quantum.ProgrammableRO.State.lookup_program]
  rw [show (Quantum.ProgrammableRO.State.mk g ProgrammableRO.empty).lookup = g from rfl]
  by_cases hj : j = sid
  · subst j
    rw [ite_eq_left rfl,ite_eq_left rfl,ite_eq_left rfl,ht]
    rcases x with ⟨u,x⟩
    cases u with
    | main =>
      rw [seedWrites_miss _ _ (by intro e; cases e),passiveFirst,AuthSender.write_main,setupWrites_main]
      simp only [honestWarmTables,readTables,Function.update_self,honestPhaseTables,
        PassiveReduction.Writes.main,passiveWrite]
      cases firstWrite (firstFlight w.n) (firstPads w.n)
        (QromOT.BatchOTq.Passive.Key.selKeys w.b (fun i => (w.ch i).2) w.K) x <;> rfl
    | challenge =>
      rw [seedWrites_hit,passiveFirst,AuthSender.write_other _ _ _ _ (by intro e; cases e),
        setupWrites_miss _ _ _ (by intro i e; cases e)]
      simp [readTables,honestWarmTables,honestPhaseTables,ChallengePatch.patched]
    | _ =>
      rw [seedWrites_miss _ _ (by intro e; cases e),passiveFirst,
        AuthSender.write_other _ _ _ _ (by intro e; cases e),
        setupWrites_miss _ _ _ (by intro i e; cases e)]
      simp [readTables,honestWarmTables,honestPhaseTables]
  · rw [ite_eq_right hj,ite_eq_right hj,ite_eq_right hj,hf j hj]
    rcases x with ⟨u,x⟩
    cases u <;> simp [readTables,honestWarmTables,Function.update_of_ne hj]

end QromOT.BatchOT.Global.CertifiedFixed
