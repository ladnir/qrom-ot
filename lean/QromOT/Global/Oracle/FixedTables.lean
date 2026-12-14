import QromOT.Protocol.FiatShamirProtocol
import CslibFrontier.Crypto.Protocols.UC.Quantum.Invariant

/-! # Fixed real Fiat–Shamir oracle tables

The native handlers consult the initial tables throughout the session. Classical
delivery, including corrupt injections, updates the protocol and mailboxes
without changing any table.
-/
noncomputable section
namespace QromOT.BatchOT.Global.FixedTables

open Cslib Cslib.Quantum Cslib.Crypto.Protocols.UC Cslib.Crypto.Protocols.UC.Quantum
open QromOT.BatchOTq

structure Tables (P : Params) where
  main : P.Table
  bind : P.BindTable
  first : P.Flight1 → BitVec P.wb
  challenge : FS.Digests P → P.Seed

variable {P : Params}

def ofState (s : FS.State P) : Tables P :=
  ⟨s.T, s.bind, s.H.first, s.H.challenge⟩

theorem senderStep_tables (s : FS.State P) :
    ofState (FS.senderStep s).2 = ofState s := by
  unfold FS.senderStep
  split
  · rfl
  · split <;> rfl
  · rfl

theorem receiverStep_tables (startAllowed : Bool) (s : FS.State P) :
    ofState (FS.receiverStep startAllowed s).2 = ofState s := by
  unfold FS.receiverStep
  split
  · split <;> rfl
  · split
    · rfl
    · split <;> rfl
  · split <;> rfl
  · rfl

theorem party_tables (C : Finset (Fin 2)) (i : Fin 2) (x : BatchInput P) (s : FS.State P) :
    ofState (FS.party C i x s).2 = ofState s := by
  unfold FS.party
  split
  · rfl
  · split <;> split <;> rfl

private theorem gate_tables {n m : ℕ} (f : (Fin n → Bool) → Fin m → Bool)
    (s : FS.State P) {out : FS.Step P}
    (h : out ∈ OracleComp.support (FS.gate f s)) : ofState out.2 = ofState s := by
  rw [FS.gate, OracleComp.mem_supportWith_bind_iff] at h
  obtain ⟨_, _, h⟩ := h
  have e : out = (none, s) := by simpa using h
  rw [e]

theorem network_tables (C : Finset (Fin 2)) (q : FS.Query P) (s : FS.State P)
    {out : FS.Step P} (h : out ∈ OracleComp.support (FS.network C q s)) :
    ofState out.2 = ofState s := by
  cases q with
  | deliver i =>
    simp only [FS.network] at h
    have e : out = (if i ∈ C then (none, s) else if i = 0 then FS.senderStep s
        else FS.receiverStep true s) := by simpa using h
    rw [e]
    split
    · rfl
    · split
      · exact senderStep_tables s
      · exact receiverStep_tables true s
  | read i =>
    have e : out = ((if i = 0 then s.fromSender else s.fromReceiver), s) := by
      simpa [FS.network] using h
    rw [e]
  | inject i m =>
    simp only [FS.network] at h
    split at h
    · have e : out = (none, s) := by simpa using h
      rw [e]
    · split at h
      · have e : out = (if 1 ∈ C then (none, {s with fromSender := some m})
            else FS.receiverStep false {s with fromSender := some m}) := by simpa using h
        rw [e]
        split
        · rfl
        · exact receiverStep_tables false _
      · have e : out = (if 0 ∈ C then (none, {s with fromReceiver := some m})
            else FS.senderStep {s with fromReceiver := some m}) := by simpa using h
        rw [e]
        split
        · rfl
        · exact senderStep_tables _
  | main => exact gate_tables _ _ h
  | bind => exact gate_tables _ _ h
  | first => exact gate_tables _ _ h
  | challenge => exact gate_tables _ _ h

/-- The native real host conditioned on its initial state. The handlers
are the two branches of the unconditioned real protocol. -/
abbrev native (C : Finset (Fin 2)) (initial : FS.State P) :
    QMachine Empty (fun _ : Empty => Empty) OracleSpec.empty
      (Sum.elim (LP P) (FS.lend P))
      (protocolSpec 2 (BatchInput P) (OTOutput P.Output) (FS.Query P) (Option (FS.Message P))) where
  State := FS.State P
  init := pure initial
  handle
    | .inl (i, x) => fun s => pure (FS.party C i x s)
    | .inr q => FS.network C q

/-- Every activation preserves the four tables under arbitrary device replies. -/
theorem native_preserves (C : Finset (Fin 2)) (initial : FS.State P) (tables : Tables P) :
    (native C initial).Preserves (fun s => ofState s = tables) := by
  apply QMachine.Preserves.of_support
  intro q s hs out hout
  rcases q with ⟨i, x⟩ | q
  · change out ∈ OracleComp.support
      (show ProbOracleComp (QPorts (Empty ⊕ LP P (i, x)) (fun _ : Empty => Empty)
        OracleSpec.empty) _ from pure (FS.party C i x s)) at hout
    have e : out = FS.party C i x s := by simpa using hout
    exact (congrArg (fun z => ofState z.2) e).trans ((party_tables C i x s).trans hs)
  · exact (network_tables C q s hout).trans hs

/-- An arbitrary adaptive prefix, with an arbitrary finite quantum reference,
ends with precisely the four tables of its initial state. -/
theorem native_runState_tables (C : Finset (Fin 2)) (initial : FS.State P)
    {W Ref α : Type} [Wires W] [Fintype Ref] [DecidableEq Ref]
    (Z : ProbOracleComp (QPorts W (Sum.elim (LP P) (FS.lend P))
      (protocolSpec 2 (BatchInput P) (OTOutput P.Output) (FS.Query P) (Option (FS.Message P)))) α)
    (ρ : DeviceState (Wires.card W) Ref Unit) :
    ∀ x ∈ ((native C initial).runState Z ρ).support, ofState x.2 = ofState initial := by
  refine QMachine.runState_support_inv _ _ ?_ (native_preserves C initial _) Z ρ
  intro s hs
  change s ∈ (ProbComp.eval (pure initial)).support at hs
  have e : s = initial := by simpa using hs
  rw [e]

theorem native_handle_eq [Nonempty P.Table] [Nonempty P.Seed] [Nonempty P.OutSeed]
    [Nonempty {Δ : P.L // P.π Δ = 1}] [Nonempty P.Salt] [Nonempty P.Offset] [Nonempty P.OutSalt]
    (C : Finset (Fin 2)) (initial : FS.State P)
    (enc : ProbComp P.EncCoins) (keys : ProbComp P.KeyCoins) (κ : ℕ) :
    (native C initial).handle = (FS.protocol P enc keys κ C).handle := rfl
end QromOT.BatchOT.Global.FixedTables
