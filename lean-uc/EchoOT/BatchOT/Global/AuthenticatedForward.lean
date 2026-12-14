import EchoOT.BatchOT.Global.AuthenticatedLayout
import EchoOT.BatchOT.Global.ReceiverRuntime
import CslibFrontier.Crypto.Protocols.UC.Quantum.ProgrammingWrapper

/-! # Authenticated forwarding of the corrupt-receiver simulator's binding write

When the receiver simulator's existing controller asks to install the binding digest,
the interpreter submits one typed assignment on the ideal functionality's private
command interface. The functionality's position supplies the authenticated session.
The setup commits the assignment without changing the ideal OT state.
-/

noncomputable section
namespace EchoOT.BatchOT.Global.AuthenticatedForward

open Cslib Cslib.Quantum Cslib.Crypto.Protocols.UC Cslib.Crypto.Protocols.UC.Quantum
open Cslib.Crypto.Protocols.UC.GlobalPort
open Cslib.Crypto.Protocols.UC.Quantum.ProgrammableRO (held wrap wrap_program)
open Cslib.Crypto.Protocols.UC.ProgrammableRO (Writes Position)
open EchoOT.BatchOT EchoOT.BatchOTq Compact AuthenticatedLayout

variable {P : Params} {Sid : Type}

/-- The private programming command carries a single binding-domain assignment. -/
def write (req : ReceiverWrite.RequestWrite P) : Writes (Value (P := P)) :=
  [⟨(⟨.bind, req.1⟩ : Key P), req.2⟩]

abbrev Back (P : Params) := OTBackdoor ⊕ Writes (Value (P := P))
abbrev Reply := OTBackdoorReply ⊕ Bool
abbrev BackL (P : Params) :=
  Quantum.ProgrammableRO.controlLend (Value (P := P)) (fun _ (_ : OTBackdoor) => Empty)
abbrev NetworkL (P : Params) := Sum.elim (LP P) (BackL P 0)
abbrev NetworkSpec (P : Params) := netSpec (RoutedNetQ 2 (BatchInput P) (Back P))
  (RoutedNetR (OTOutput P.Output) Reply)

/-- The original transitions of the ideal batch OT functionality. -/
def ideal (P : Params) :
    QIdealFunctionality 2 (BatchInput P) (OTOutput P.Output) OTBackdoor OTBackdoorReply
      (fun _ => LP P) (fun _ _ => Empty) where
  State := BatchState P
  init _ _ := pure {}
  onInput _ i x s := pure (inputStep i x s)
  onBackdoor _ q s := pure (backdoorStep q s)

variable [Session Sid]

abbrev AddrBits (P : Params) (Sid : Type) [Session Sid] := GlobalLayout.addressBits P Sid
abbrev ReplyBits (P : Params) := GlobalLayout.answerBits P
abbrev LocalL (P : Params) (Sid : Type) [Session Sid] :=
  Quantum.ProgrammableRO.Lend (V := Value (P := P)) (AddrBits P Sid) (ReplyBits P)
abbrev LocalR (P : Params) := Quantum.ProgrammableRO.Reply (Value (P := P))
abbrev Access (sid : Sid) (C : Finset (Fin 2)) := access (held sid 2) Position.party C

/-- The programming wrapper at the target ideal functionality's reserved position. -/
abbrev protocol (sid : Sid) :=
  wrap (AddrBits P Sid) (ReplyBits P) sid (Value (P := P)) (ideal P)

/-- Bind the reserved ideal functionality to its authenticated setup position. -/
abbrev boundProtocol (sid : Sid) :=
  Quantum.GlobalPort.bindTarget (LG := fun _ => LocalL P Sid) (B := LocalR P)
    (D := held sid 2) (protocol (P := P) sid)

abbrev Ports (P : Params) (sid : Sid) (C : Finset (Fin 2)) :=
  QPorts (ReceiverRuntime.W P Sid)
    (Sum.elim (NetworkL P) (Inside (Access sid C) (LocalL P Sid)))
    (NetworkSpec P ⊕ₒ Inside (Access sid C) (LocalR P))

abbrev Run (P : Params) (sid : Sid) (C : Finset (Fin 2)) := ProbOracleComp (Ports P sid C)

/-- Interpret the imports of the checked receiver controller. Its direct setup
origin can read publicly. Its routed backdoor command can request programming.
The receiver-specific corruption guard still governs this command. -/
def redirect (sid : Sid) (C : Finset (Fin 2)) :
    (q : QOp (ReceiverRuntime.W P Sid) ⊕ (Σ g,
        Sum.elim (ReceiverRuntime.NetworkL P)
          (Programmable.PublicLend (AddrBits P Sid) (ReplyBits P)) g ↪ ReceiverRuntime.W P Sid)) →
      Run P sid C (ReceiverRuntime.RuntimeSpec P Sid q)
  | .inl op => ProbOracleComp.query (spec := Ports P sid C) (.inl op)
  | .inr ⟨.inr .eval, e⟩ =>
    ProbOracleComp.query (spec := Ports P sid C) (.inr ⟨.inr (⟨.adversary, trivial⟩, .eval), e⟩)
  | .inr ⟨.inl (.inl q), e⟩ =>
    ProbOracleComp.query (spec := Ports P sid C) (.inr ⟨.inl (.inl q), e⟩)
  | .inr ⟨.inl (.inr (.inl q)), e⟩ =>
    ProbOracleComp.query (spec := Ports P sid C) (.inr ⟨.inl (.inr (.inl q)), e⟩)
  | .inr ⟨.inl (.inr (.inr req)), e⟩ =>
    if C = {1} then
      ProbOracleComp.query (spec := Ports P sid C) (.inr ⟨.inl (.inr (.inr (write req))), e⟩)
    else pure (.inr (.inr false))

/-- Run the checked receiver controller on the authentically scoped imports. -/
def simulator [DecidableEq Sid] [Nonempty P.Table] [Nonempty P.Seed] [Nonempty P.Offset]
    [Nonempty P.Salt] [Nonempty P.OutSalt] (sid : Sid) (encS : ProbComp P.EncCoins) :
    Quantum.GlobalPort.ScopedAdv 2 (held sid 2) Position.party (BatchInput P) (OTOutput P.Output)
      (Back P) Reply (ReceiverRuntime.Schedule P) (Option (FS.Message P))
      (fun _ => LocalL P Sid) (LocalR P)
      (fun _ => LP P) (BackL P) (fun _ _ => Empty) where
  Reg _ := ReceiverRuntime.Reg P Sid
  machine k C :=
    { State := ReceiverRuntime.Memory P
      init := ((ReceiverRuntime.simulator sid encS) k C).init
      handle q s := ProbOracleComp.simulate (redirect sid C) (ReceiverRuntime.step sid encS q s) }

/-- The exact program used by the F4 continuation requests one private backdoor
call with the singleton assignment. The Boolean result controls F4 publication. -/
def install (sid : Sid) (req : ReceiverWrite.RequestWrite P) : Run P sid {1} Bool :=
  (fun
    | .inr (.inr ok) => ok
    | _ => false) <$>
    ProbOracleComp.query (spec := Ports P sid {1})
      (.inr ⟨.inl (.inr (.inr (write req))),
        (Function.Embedding.ofIsEmpty : Empty ↪ ReceiverRuntime.W P Sid)⟩)

theorem redirect_install (sid : Sid) (req : ReceiverWrite.RequestWrite P) :
    ProbOracleComp.simulate (redirect sid {1}) (ReceiverRuntime.install (Sid := Sid) req) =
      install sid req := by
  unfold ReceiverRuntime.install ReceiverRuntime.callNet install
  rw [ProbOracleComp.simulate_bind, ProbOracleComp.simulate_query]
  simp only [redirect, ite_true, ProbOracleComp.simulate_pure, map_eq_pure_bind]
  apply bind_congr
  rintro (_ | _ | ok) <;> rfl

/-- The authenticated execution stamps the write at the ideal functionality's
position and leaves the ordinary ideal OT state intact. -/
theorem protocol_install (sid : Sid) (k : ℕ) (req : ReceiverWrite.RequestWrite P) (st : BatchState P) :
    ((boundProtocol (P := P) sid k {1}).handle (.inr (.inr (write req)))).run st =
      (fun ok => (Sum.inr ok, st)) <$> ProbOracleComp.query
        (spec := QPorts (Empty ⊕ Empty)
          (Stamped (Position Sid 2) (LocalL P Sid)) (Stamped (Position Sid 2) (LocalR P)))
        (.inr ⟨(.component ⟨sid, none⟩, .program (write req)), Function.Embedding.inr⟩) :=
  wrap_program _ _ sid (ideal P) k {1} (write req) st

section Runtime

variable [Nonempty P.Table] [Nonempty P.Seed] [Nonempty P.Offset]

/-- On the actual first keys activation, F4 follows the original reads and
coins. Its sole private command writes the generated packet and the stored digest. -/
theorem process_keys (sid : Sid) (encS : ProbComp P.EncCoins)
    (mem : ReceiverCore.Memory P) (K : P.Flight1) (phase : mem.phase = .wait1) :
    ProbOracleComp.simulate (redirect sid {1}) (ReceiverRuntime.process sid encS mem (.keys K)) = (do
      let d ← ProbOracleComp.simulate (redirect sid {1}) (ReceiverRuntime.readFirst sid K)
      let ρ ← ProbOracleComp.simulate (redirect sid {1}) (ReceiverRuntime.readChallenge sid (d, mem.h))
      let o ← ProbOracleComp.sample (ProbComp.uniform (P.Check → ZMod 2))
      let f4 ← ProbOracleComp.simulate (redirect sid {1}) (ProbOracleComp.simulate
        (ReceiverRuntime.coreInterpret sid)
        (ProbOracleComp.simulate ReceiverCore.oracle
          (Compact.readReceiverF4 encS mem.r mem.η mem.ξ K ρ o)))
      let ok ← install sid (f4.1, mem.h)
      let pre := {mem with phase := .wait3 K, out := some (.f2 mem.h), rOut := some (.f3 ρ)}
      return if ok then (some (.response f4), ReceiverWriteSource.afterF4 pre f4) else (none, mem)) := by
  rw [ReceiverRuntime.process_keys sid encS mem K phase]
  simp only [ProbOracleComp.simulate_bind, ProbOracleComp.simulate_sample, redirect_install,
    ProbOracleComp.simulate_pure]

end Runtime

section Effect

variable [DecidableEq Sid]

omit [Session Sid] in
/-- At the reachable pre-write state, the authenticated setup and the guarded
setup return the same acknowledgement and the entire same effective table.
The input table may already contain arbitrarily many foreign writes. -/
theorem program_agrees (sid : Sid) (req : ReceiverWrite.RequestWrite P)
    (old : Programmable.State P Sid)
    (state : Quantum.ProgrammableRO.State Sid (Value (P := P)))
    (table : state.lookup = readTables old.tables)
    (fresh : old.registered sid = none) (unused : old.spent sid = false) :
    let guarded := Programmable.installFresh old sid (.receiver req.1 req.2)
    let authenticated := state.program (.component (⟨sid, none⟩ : Position Sid 2)) (write req)
    guarded.1 = authenticated.1 ∧ authenticated.2.lookup = readTables guarded.2.tables := by
  dsimp only
  let batch := Programmable.Batch.receiver req.1 req.2
  let mid := (Programmable.register old sid .receiver).2
  have hregistered : mid.registered sid = some batch.role := by
    simp [mid, batch, Programmable.register, Programmable.Batch.role, fresh]
  have hspent : mid.spent sid = false := by
    simp [mid, Programmable.register, fresh, unused]
  rw [Programmable.installFresh_success old sid batch fresh unused]
  change true = _ ∧ _ = readTables (Programmable.program mid sid batch).2.tables
  rw [Programmable.program_at mid sid batch hregistered hspent]
  constructor
  · rfl
  · change _ = readTables (Function.update mid.tables sid (batch.apply (mid.tables sid)))
    rw [Programmable.register_tables old sid .receiver]
    funext ⟨j, x⟩
    rw [Quantum.ProgrammableRO.State.lookup_program, table]
    by_cases hj : j = sid
    · subst j
      rw [ite_eq_left rfl]
      rcases x with ⟨domain, x⟩
      cases domain
      · simp [write, readTables, batch, Programmable.Batch.apply, List.dlookup_cons_ne]
      · by_cases hx : x = req.1
        · subst x
          simp [write, readTables, batch, Programmable.Batch.apply]
        · have hx' : (⟨.bind, x⟩ : Key P) ≠ ⟨.bind, req.1⟩ := by
            intro he
            exact hx (Sigma.mk.inj_iff.mp he).2.eq
          simp [write, readTables, batch, Programmable.Batch.apply, List.dlookup_cons_ne, hx, hx']
      · simp [write, readTables, batch, Programmable.Batch.apply, List.dlookup_cons_ne]
      · simp [write, readTables, batch, Programmable.Batch.apply, List.dlookup_cons_ne]
    · rw [ite_eq_right hj]
      rcases x with ⟨domain, x⟩
      cases domain <;> simp [readTables, Function.update_of_ne hj]

end Effect

end EchoOT.BatchOT.Global.AuthenticatedForward
