import QromOT.Global.Authenticated.Simulator

/-! # Pathwise storage of the actual authenticated foreign-write compiler -/

noncomputable section
set_option backward.isDefEq.respectTransparency false

namespace QromOT.BatchOT.Global.CertifiedReplay

open Cslib Cslib.Quantum Cslib.Crypto.Protocols.UC Cslib.Crypto.Protocols.UC.Quantum
open Cslib.Crypto.Protocols.UC.GlobalPort (Stamped)
open Cslib.Crypto.Protocols.UC.ProgrammableRO (Position Writes)
open QromOT.BatchOTq AuthenticatedLayout AuthReceiverReplay
open OracleComp (IsCostBounded IsCostBoundedPot)

variable {P : Params} {Sid J W : Type} [Session Sid] [DecidableEq Sid] {L R : J → Type}

omit [DecidableEq Sid] in
/-- The read batches return the addresses in submission order, including
duplicates. This law holds for every path through the read program. -/
theorem readBatch_addresses (e : Scratch P Sid ↪ W) (s : Sid)
    (w : Writes (Value (P := P))) (d : Cache P Sid)
    (hm : d ∈ OracleComp.support (readBatch (L := L) (R := R) e s w)) :
    d.map Prod.fst = w.map (fun x => encodeAddress s x.1) := by
  induction w generalizing d with
  | nil =>
    have hd : d = [] := by simpa [readBatch] using hm
    simp [hd]
  | cons cell tail ih =>
    obtain ⟨x,v⟩ := cell
    rw [readBatch, OracleComp.mem_supportWith_bind_iff] at hm
    obtain ⟨old, _, hm⟩ := hm
    rw [OracleComp.mem_supportWith_bind_iff] at hm
    obtain ⟨next, hn, hm⟩ := hm
    have hd : d = (encodeAddress s x, old + encodeAnswer (Sid := Sid) x v) :: next := by simpa using hm
    simp only [hd,List.map_cons,ih next hn]

omit [DecidableEq Sid] in
theorem readBatch_length (e : Scratch P Sid ↪ W) (s : Sid)
    (w : Writes (Value (P := P))) (d : Cache P Sid)
    (hm : d ∈ OracleComp.support (readBatch (L := L) (R := R) e s w)) :
    d.length = w.length := by
  simpa only [List.length_map] using congrArg List.length (readBatch_addresses e s w d hm)

/-- This charge counts submitted assignments only. A separate activation
budget is needed to price even an empty program request. -/
abbrev entries {P : Params} {Sid J : Type} :
    J ⊕ (GlobalPort.Caller (Position Sid 2) × Quantum.ProgrammableRO.Request (Value (P := P))) → ℕ :=
  AuthenticatedAbsorb.direct (AuthReceiverReplayCaller.writeCost (P := P))

/-- A single actual compiler step either preserves the old cache or prepends
exactly the accepted batch. No incoming reply can inflate it. -/
theorem handle_length (t : Sid) (q)
    (d : Cache P Sid) (x : _) (hx : x ∈ OracleComp.support (((machine (L := L) (R := R) t).handle q).run d)) :
    x.2.length ≤ entries (P := P) q + d.length := by
  rcases q with j | ⟨c, _ | w⟩
  · simp only [machine, StateT.run, OracleComp.mem_supportWith_map_iff] at hx
    obtain ⟨_,_,rfl⟩ := hx
    exact Nat.le_add_left _ _
  · simp only [machine, StateT.run, OracleComp.mem_supportWith_bind_iff] at hx
    obtain ⟨_,_,_,_,hx⟩ := hx
    have he : x = ((),d) := by simpa using hx
    rw [he]
    exact Nat.le_add_left _ _
  · rcases c with _ | _ | ⟨s, _ | i⟩
    · have he : x = (false,d) := by simpa [machine, StateT.run] using hx
      rw [he]
      exact Nat.le_add_left _ _
    · have he : x = (false,d) := by simpa [machine, StateT.run] using hx
      rw [he]
      exact Nat.le_add_left _ _
    · by_cases h : s = t
      · have he : x = (false,d) := by simpa [machine, StateT.run, h] using hx
        rw [he]
        exact Nat.le_add_left _ _
      · simp only [machine, StateT.run, h, ite_false, OracleComp.mem_supportWith_bind_iff] at hx
        obtain ⟨next, hn, hx⟩ := hx
        have he : x = (true,next ++ d) := by simpa using hx
        rw [he]
        simp only [List.length_append, readBatch_length _ _ _ _ hn]
        exact le_rfl
    · have he : x = (false,d) := by simpa [machine, StateT.run] using hx
      rw [he]
      exact Nat.le_add_left _ _

/-- The supported outputs of any potential-bounded program satisfy its
potential bound, independently of whether all syntactic replies are realizable. -/
theorem potential_support {ι α : Type} {S : ι → Type} {cost : ι → ℕ} {Φ : α → ℕ}
    {p : OracleComp S α} {n : ℕ} (h : IsCostBoundedPot cost Φ p n)
    {x : α} (hx : x ∈ OracleComp.support p) : Φ x ≤ n := by
  induction h with
  | pure a n h =>
    have he : x = a := by simpa using hx
    exact he.symm ▸ h
  | liftBind q cont n hc ih =>
    rw [OracleComp.mem_supportWith_bind_iff] at hx
    obtain ⟨z,_,hz⟩ := hx
    exact (ih z hz).trans (Nat.le_add_right _ _)

/-- Every possible execution prefix with a write-entry allowance bounds
the exact replay dictionary size by initial length plus that allowance. -/
theorem runFrom_length {α : Type} (t : Sid)
    (Y : ProbOracleComp (WidePorts P Sid W L R) α) {Qw : ℕ}
    (hq : IsCostBounded (portCost (entries (P := P))) Y Qw)
    (d : Cache P Sid) (x : α × Cache P Sid)
    (hx : x ∈ OracleComp.support (((machine (L := L) (R := R) t).host W).runFrom Y d)) :
    x.2.length ≤ d.length + Qw := by
  have hs := QMachine.isCostBoundedPot_host_runFrom (machine (L := L) (R := R) t) W
    (cI := fun _ => 0) List.length
    (fun q s => by
      have hz : IsCostBounded (portCost (fun _ => 0)) ((((machine (L := L) (R := R) t).handle q).run s)) 0 :=
        IsCostBounded.of_forall_cost_eq_zero (fun x => by rcases x with _ | _ | _ <;> rfl) _
      have h := IsCostBoundedPot.of_isCostBounded_support (m := entries (P := P) q + s.length) hz
        (fun a ha => handle_length t q s a ha)
      simpa only [Nat.add_zero] using h) hq d
  rw [Nat.add_comm]
  exact potential_support hs hx

end QromOT.BatchOT.Global.CertifiedReplay
