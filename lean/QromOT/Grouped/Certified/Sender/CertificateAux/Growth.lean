import QromOT.Grouped.Certified.Sender.CertificateAux.Eval

/-! # X4m2 (growth): the encoded state grows by at most a linear bound in the request

Party and network activations replace the fixed-width memory word (`stateEnc_memory_length`),
control and evaluation activations keep the state, and a programming activation prepends one
cell per valid frame of the batch word (`program_cache`). Each cell is the framed session word
(`Session.wire` wide) followed by the frame, so the cache word grows by at most
`2 * (4 * wire + 3) * |batch|` bits (`frames_sum_le`, `added_le`).

* `growth`: `4 * (4 * wire + 3) * |request|`, polynomial (`growth_poly`).
* `step_preserve`: the certificate's `preserve` field, on every channel.
-/
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1600000
set_option synthInstance.maxSize 4096
namespace QromOT.BatchOT.Grouped.Lattice.Certified.SenderCert
open Cslib Cslib.Quantum Cslib.Probability Cslib.Crypto.Protocols.UC Cslib.Crypto.Protocols.UC.Quantum
open Cslib.Crypto.Protocols.UC.Quantum.Computational
open QromOT.BatchOTq QromOT.BatchOT.Grouped.Shape QromOT.BatchOT.Grouped.Shape.Encoding
open QromOT.BatchOT.Grouped.Lattice.FourWay QromOT.BatchOT.Grouped.Lattice.Certified.Seeded
open QromOT.BatchOT.Global.CertifiedGate
open QromOT.BatchOT.Global.CertifiedNetworkPorts (word readWord readWord_word)
open QromOT.BatchOT.Global.CertifiedSetupWords (inCode originDecode)
open Turing.MultiTapeTM ComputableInPolyTime
open Cslib.Encoding (encProd encBits encBool encList delimit undelimit dropDelimited length_delimit)
open FS.Seeded FS.Growing Direct Gate SenderMachine

/-- The frames of a word fit in twice its length, counting one delimiter per frame. -/
theorem frames_sum_le (v : List Bool) :
    ((frames v).map fun f => 2 * f.length + 1).sum ≤ 2 * v.length := by
  by_cases hv : v = []
  · subst hv; simp
  · rw [frames_of_ne_nil hv, List.map_cons, List.sum_cons]
    have h1 := length_undelimit_add_dropDelimited_le v
    have h2 := length_dropDelimited_lt hv
    have h3 := frames_sum_le (dropDelimited v)
    omega
termination_by v.length
decreasing_by exact length_dropDelimited_lt hv

/-- Prefixing a framed word to some of the frames costs a factor `4 * |u| + 3`. -/
theorem added_le (u : List Bool) (P : List Bool → Bool) (L : List (List Bool)) :
    (encList encBits ((L.filter P).map fun e => delimit u ++ e)).length ≤
      (4 * u.length + 3) * (L.map fun f => 2 * f.length + 1).sum := by
  induction L with
  | nil => simp
  | cons f L ih =>
    rw [List.filter_cons, List.map_cons, List.sum_cons]
    split
    · rw [List.map_cons, Cslib.Encoding.length_encList, List.map_cons, List.sum_cons,
        List.length_cons]
      rw [Cslib.Encoding.length_encList] at ih
      simp only [Cslib.Encoding.encBits_apply, id, List.length_append, length_delimit] at ih ⊢
      have key : 4 * u.length + 2 * f.length + 3 ≤ (4 * u.length + 3) * (2 * f.length + 1) := by
        nlinarith
      rw [Nat.mul_add]
      linarith
    · nlinarith

variable {Sid : Type} [Global.Session Sid]

/-- The session word of an origin is at most one wire wide. -/
theorem originSession_length (c : GlobalPort.Caller (ProgrammableRO.Position Sid 2)) :
    (originSession c).length ≤ (Global.Session.wire (Sid := Sid)).width := by
  rcases c with _ | _ | ⟨i, _ | _⟩
  · exact Nat.zero_le _
  · exact Nat.zero_le _
  · exact (QromOT.BatchOT.Global.CertifiedPartyUniform.length_word _ _).le
  · exact Nat.zero_le _

/-- Replacing the memory keeps the length of the state word. -/
theorem stateEnc_memory_length (k : ℕ) (st : SenderState Sid k) (m : (shape k).Memory) :
    (stateEnc Sid k {st with memory := m}).length = (stateEnc Sid k st).length := by
  simp only [stateEnc_apply, stateWords, wordsEnc_apply, List.length_append, length_delimit,
    QromOT.BatchOT.Global.CertifiedPartyUniform.length_word]
  rfl

variable (Sid) in
/-- **The growth bound** of one activation. -/
def growth (_p : PPTParam 0) (r : List Bool) : ℕ :=
  4 * (4 * (Global.Session.wire (Sid := Sid)).width + 3) * r.length

/-- The state word after a programming step. -/
theorem program_length (k : ℕ) (r s : List Bool) :
    (stateEnc Sid k {stateDecode Sid k s with cache := (programOut (Sid := Sid) k r s).2}).length ≤
      (stateEnc Sid k (stateDecode Sid k s)).length +
        4 * (4 * (Global.Session.wire (Sid := Sid)).width + 3) * r.length := by
  rw [stateEnc_cache, programOut, program_cache, stateEnc_decode]
  have hv := Cslib.Encoding.length_dropDelimited_le r
  split
  · simp only [wordsEnc_apply, List.length_append, length_delimit,
      QromOT.BatchOT.Global.CertifiedPartyUniform.length_word]
    have h1 := added_le (originSession (originDecode Sid (undelimit r)))
      (inCode (setupEntry k)) (frames (dropDelimited r))
    have h2 := frames_sum_le (dropDelimited r)
    have h3 := originSession_length (originDecode Sid (undelimit r))
    have h4 : (4 * (originSession (originDecode Sid
        (undelimit r))).length + 3) * ((frames (dropDelimited r)).map
          fun f => 2 * f.length + 1).sum ≤
        (4 * (Global.Session.wire (Sid := Sid)).width + 3) * (2 * r.length) :=
      Nat.mul_le_mul (by omega) (h2.trans (by omega))
    have h5 := Nat.mul_le_mul_left 2 (h1.trans h4)
    have h6 : 2 * ((4 * (Global.Session.wire (Sid := Sid)).width + 3) * (2 * r.length)) =
        4 * (4 * (Global.Session.wire (Sid := Sid)).width + 3) * r.length := by ring
    omega
  · simp only [wordsEnc_apply, List.length_append, length_delimit,
      QromOT.BatchOT.Global.CertifiedPartyUniform.length_word]
    omega

section Preserve
variable [DecidableEq Sid] (G : GateCircuit Sid) (sid : Sid) (w : Polynomial ℕ)
  {AQ AR : ℕ → Type} {LA : (k : ℕ) → ℕ → AQ k → Type}
  (external : Presentation (fun k => LA k k) (fun k => netSpec (AQ k) (AR k)))

/-- **Every supported activation grows the state word by at most `growth`.** -/
theorem step_preserve (p : PPTParam 0) (request : (senderImports sid external).Channel × List Bool)
    (st : SenderState Sid p.secParam) :
    ∀ out ∈ OracleComp.support (step G sid w external p request (stateEnc Sid p.secParam st)),
      out.2.length ≤ (stateEnc Sid p.secParam st).length + growth Sid p request.2 := by
  intro out hout
  unfold growth
  rcases request with ⟨((u | u) | b), r⟩
  · change out ∈ OracleComp.support (step G sid w external p (.inl (.inl ()), r) _) at hout
    rw [step_party] at hout
    obtain rfl : out = _ := hout
    rw [stateEnc_memory_length, stateDecode_enc]
    exact Nat.le_add_right _ _
  · change out ∈ OracleComp.support (step G sid w external p (.inl (.inr ()), r) _) at hout
    rcases r with _ | ⟨_ | _, t⟩
    · rw [step_routed_party G sid w external p [] _ rfl] at hout
      obtain rfl : out = _ := hout
      rw [stateDecode_enc]
      exact Nat.le_add_right _ _
    · rw [step_routed_party G sid w external p (false :: t) _ rfl] at hout
      obtain rfl : out = _ := hout
      rw [stateDecode_enc]
      exact Nat.le_add_right _ _
    · rw [step_routed_net] at hout
      obtain rfl : out = _ := hout
      rw [stateEnc_memory_length, stateDecode_enc]
      exact Nat.le_add_right _ _
  · cases b
    · rw [step_eval] at hout
      obtain ⟨_, _, rfl⟩ := OracleComp.mem_supportWith_map_iff.mp hout
      rw [stateDecode_enc]
      exact Nat.le_add_right _ _
    · rw [step_program] at hout
      obtain rfl : out = _ := hout
      refine (program_length (Sid := Sid) p.secParam r (stateEnc Sid p.secParam st)).trans
        (le_of_eq ?_)
      rw [stateDecode_enc]

end Preserve

end QromOT.BatchOT.Grouped.Lattice.Certified.SenderCert
