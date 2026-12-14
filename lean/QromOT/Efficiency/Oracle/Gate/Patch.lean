import QromOT.Efficiency.Oracle.Gate.Sender
import QromOT.Global.Authenticated.Sender.Write

/-! # A linear list of target corrections for the sender's fixed-tape test -/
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

def setupRows (P : Params) := (List.finRange (Fintype.card P.Row)).map P.rowEnum.symm

def setupWrites (ch : CorruptSender.Lattice.Challenge P) (xs : List P.Row) :
    Writes (Value (P := P)) :=
  xs.map fun i => ⟨(⟨.main, (⟨.setupRow,i⟩ : P.Addr)⟩ : Key P), (ch i).1⟩

theorem setupWrites_row (ch : CorruptSender.Lattice.Challenge P) (xs : List P.Row)
    (i : P.Row) :
    (setupWrites ch xs).dlookup (⟨.main, (⟨.setupRow,i⟩ : P.Addr)⟩ : Key P) =
       if i ∈ xs then some (ch i).1 else none := by
  induction xs with
  | nil => simp [setupWrites]
  | cons j xs ih =>
    by_cases h : i = j
    · subst j
      simp [setupWrites]
    · have hk : (⟨.main, (⟨.setupRow,i⟩ : P.Addr)⟩ : Key P) ≠
          ⟨.main, (⟨.setupRow,j⟩ : P.Addr)⟩ :=
        fun e => h (Sigma.mk.inj_iff.mp (Sigma.mk.inj_iff.mp e).2.eq).2.eq
      simp only [setupWrites,List.map_cons,List.mem_cons,h,false_or]
      rw [List.dlookup_cons_ne _ _ hk]
      exact ih

theorem setupWrites_miss (ch : CorruptSender.Lattice.Challenge P) (xs : List P.Row)
    (x : Key P) (h : ∀ i, x ≠ ⟨.main,(⟨.setupRow,i⟩ : P.Addr)⟩) :
    (setupWrites ch xs).dlookup x = none := by
  induction xs with
  | nil => rfl
  | cons j xs ih =>
    simp only [setupWrites,List.map_cons]
    rw [List.dlookup_cons_ne _ _ (h j)]
    exact ih

theorem setupWrites_main (ch : CorruptSender.Lattice.Challenge P) (x : P.Addr) :
    (setupWrites ch (setupRows P)).dlookup (⟨.main,x⟩ : Key P) =
      setupWrite (fun i => (ch i).1) x := by
  obtain ⟨u,i⟩ := x
  cases u with
  | setupRow =>
    have h : i ∈ setupRows P :=
      List.mem_map.mpr ⟨P.rowEnum i, List.mem_finRange _, P.rowEnum.symm_apply_apply i⟩
    rw [setupWrites_row,ite_eq_left h]
    rfl
  | _ =>
    rw [setupWrites_miss _ _ _ (by intro j e; cases e)]
    rfl

def firstWrites (d : Coins P) (ch : CorruptSender.Lattice.Challenge P) :=
  AuthSender.write (firstFlight d.n) (firstPads d.n)
    (fun i a => if a = d.b i then P.pubKey (ch i).1 (d.kc i) else (ch i).2)

def patched (base : Bank P Sid) (sid : Sid) (d : Coins P)
    (ch : CorruptSender.Lattice.Challenge P) : Bank P Sid :=
  let c := Caller.component (⟨sid,none⟩ : Position Sid 2)
  ((base.program c (setupWrites ch (setupRows P))).2.program c (firstWrites d ch)).2

omit [Session Sid] in
theorem patched_lookup (sidCode : Sid ↪ BitString s) (C : Codecs P)
    (sid : Sid) {k : Bool → ℕ} (seeds : DomainSeed sidCode C k)
    (ch : CorruptSender.Lattice.Challenge P) (d : Coins P) :
    (patched ⟨splitSeedTable sidCode C sid seeds, ProgrammableRO.empty⟩ sid d ch).lookup =
      readTables (directTables sidCode C sid seeds ch d) := by
  funext ⟨j,x⟩
  unfold patched
  rw [Quantum.ProgrammableRO.State.lookup_program,Quantum.ProgrammableRO.State.lookup_program]
  have hbase : (Quantum.ProgrammableRO.State.mk (splitSeedTable sidCode C sid seeds)
      ProgrammableRO.empty).lookup = splitSeedTable sidCode C sid seeds := rfl
  rw [hbase]
  by_cases hj : j = sid
  · subst j
    rw [ite_eq_left rfl,ite_eq_left rfl,splitSeedTable_target]
    rcases x with ⟨u,x⟩
    cases u with
    | main =>
      rw [firstWrites,AuthSender.write_main,setupWrites_main]
      simp only [directTables,readTables,Function.update_self,Coins.table_eq,Coins.write,activeWrite]
      cases firstWrite (firstFlight d.n) (firstPads d.n)
        (fun i a => if a = d.b i then P.pubKey (ch i).1 (d.kc i) else (ch i).2) x <;> rfl
    | _ =>
      rw [firstWrites, AuthSender.write_other _ _ _ _ (by intro e; cases e),
        setupWrites_miss _ _ _ (by intro i e; cases e)]
      simp [readTables,directTables]
  · rw [ite_eq_right hj,ite_eq_right hj,splitSeedTable_foreign _ _ _ _ _ hj]
    rcases x with ⟨u,x⟩
    cases u <;> simp [readTables,directTables,Function.update_of_ne hj,unpack]


def targetPatch (sid : Sid) (base : Word (A P Sid) → Word (B P))
    (ch : CorruptSender.Lattice.Challenge P) (d : Coins P) : Cache P Sid :=
  deltaBatch base sid (firstWrites d ch) ++ deltaBatch base sid (setupWrites ch (setupRows P))

omit [DecidableEq Sid] in
theorem targetPatch_length (sid : Sid) (base : Word (A P Sid) → Word (B P))
    (ch : CorruptSender.Lattice.Challenge P) (d : Coins P) :
    (targetPatch sid base ch d).length = 5 * Fintype.card P.Row := by
  simp only [targetPatch,List.length_append,deltaBatch,List.length_map,firstWrites,
    AuthSender.write_length,setupWrites,setupRows,List.length_finRange]
  omega

def seedBase (sidCode : Sid ↪ BitString s) (C : Codecs P)
    (sid : Sid) {k : Bool → ℕ} (seeds : DomainSeed sidCode C k) :=
  Programmable.answer (GlobalLayout.layout P Sid)
    {tables := unpack (splitSeedTable sidCode C sid seeds)}

/-- The target overwrite costs five entries per row. All other sessions
retain their original seeded bank. This identity includes invalid addresses. -/
theorem targetPatch_correct (sidCode : Sid ↪ BitString s) (C : Codecs P)
    (sid : Sid) {k : Bool → ℕ} (seeds : DomainSeed sidCode C k)
    (ch : CorruptSender.Lattice.Challenge P) (d : Coins P) :
    let base := seedBase sidCode C sid seeds
    answer base (targetPatch sid base ch d) = directBase sidCode C sid seeds ch d := by
  let g : Bank P Sid := ⟨splitSeedTable sidCode C sid seeds, ProgrammableRO.empty⟩
  have hb : seedBase sidCode C sid seeds = bankAnswer g := by
    unfold seedBase
    rw [← answer_native]
    simp only [read_unpack]
    rfl
  have h := answer_program _ _ _ sid (setupWrites ch (setupRows P)) (agrees_empty sid g).2
  rw [List.append_nil] at h
  have h' := answer_program _ _ _ sid (firstWrites d ch) h
  dsimp only
  rw [hb,targetPatch,h']
  change bankAnswer (patched g sid d ch) = _
  unfold directBase
  rw [← answer_native]
  unfold bankAnswer Quantum.ProgrammableRO.State.answer
  rw [patched_lookup]
  rfl

end QromOT.BatchOT.Global.CertifiedFixed
