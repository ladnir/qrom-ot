import QromOT.Efficiency.Reduction.Stamped
import CslibFrontier.Crypto.Protocols.UC.Quantum.Invariant

namespace QromOT.BatchOT.Global.CertifiedFixed
open Cslib Cslib.Quantum Cslib.Crypto Cslib.Crypto.Protocols.UC Cslib.Crypto.Protocols.UC.Quantum
open QromOT.BatchOTq AuthenticatedLayout AuthReceiverReplay
open AuthReceiverReplayCaller (LocalL LocalR)
open Cslib.Crypto.Protocols.UC.GlobalPort (Caller)
open Cslib.Crypto.Protocols.UC.ProgrammableRO (Position Writes)

set_option backward.isDefEq.respectTransparency false

variable {P : Params} {Sid W O : Type} [Session Sid] [DecidableEq Sid]

/-- Exactly the stamped acceptance condition and the ordered cache effect
on each possible execution path. Accepted writes preserve duplicates. -/
def programCacheEffect (t : Sid) (c : Caller (Position Sid 2)) (w : Writes (Value (P := P)))
    (d : Cache P Sid) (ack : Bool) (next : Cache P Sid) : Prop :=
  match c with
  | .component ⟨sid, none⟩ =>
    if sid = t then ack = false ∧ next = d
    else ack = true ∧ ∃ chunk : Cache P Sid,
      chunk.map Prod.fst = w.map (fun x => encodeAddress sid x.1) ∧ next = chunk ++ d
  | _ => ack = false ∧ next = d

private theorem replay_handle_program_support (t : Sid) (k : ℕ)
    (c : Caller (Position Sid 2)) (w : Writes (Value (P := P)))
    (d : Cache P Sid) (a : Bool × Cache P Sid)
    (h : a ∈ OracleComp.support (((AuthReceiverReplay.machine (L := LocalL P k)
      (R := LocalR P) t).handle (.inr (c, .program w))).run d)) :
    programCacheEffect t c w d a.1 a.2 := by
  rcases c with _ | _ | ⟨sid, _ | p⟩
  · have he : a = (false,d) := by simpa [machine, StateT.run] using h
    simp [programCacheEffect, he]
  · have he : a = (false,d) := by simpa [machine, StateT.run] using h
    simp [programCacheEffect, he]
  · by_cases ht : sid = t
    · have he : a = (false,d) := by simpa [machine, StateT.run, ht] using h
      simp [programCacheEffect, he, ht]
    · simp only [machine, StateT.run, ht, ite_false, OracleComp.mem_supportWith_bind_iff] at h
      obtain ⟨chunk, hc, h⟩ := h
      have he : a = (true,chunk ++ d) := by simpa using h
      exact (show programCacheEffect t (.component ⟨sid,none⟩) w d a.1 a.2 by
        simp only [programCacheEffect, ite_eq_right ht, he]
        exact ⟨True.intro, chunk, CertifiedReplay.readBatch_addresses _ sid w chunk hc, rfl⟩)
  · have he : a = (false,d) := by simpa [machine, StateT.run] using h
    simp [programCacheEffect, he]

/-- Running an actual stamped activation through the fixed target and foreign
bank changes neither authorization nor the order of the replay-cache append. -/
theorem stamped_program_support (K : ForeignSeed.TargetMachine P O)
    (t : Sid) (bank : Sid → FixedTables.Tables P) (k : ℕ)
    (c : Caller (Position Sid 2)) (w : Writes (Value (P := P))) (e : Empty ↪ W)
    (st : (stampedMachine (W := W) K t bank k).State)
    (v : Bool × (stampedMachine (W := W) K t bank k).State)
    (h : v ∈ OracleComp.support
      (((stampedMachine (W := W) K t bank k).handle (.inr ⟨.inr (c, .program w), e⟩)).run st)) :
    programCacheEffect t c w st.1 v.1 v.2.1 := by
  simp only [stampedMachine, Machine.comp, StateT.run, OracleComp.mem_supportWith_map_iff] at h
  obtain ⟨a, ha, rfl⟩ := h
  have hp := Machine.mem_support_runFrom_fst (fixedPublicMachine K t bank k) _ st.2 ha
  exact replay_handle_program_support t k c w st.1 a.1
    ((mem_support_simulate_wireMap _ _).mp hp)

end QromOT.BatchOT.Global.CertifiedFixed
