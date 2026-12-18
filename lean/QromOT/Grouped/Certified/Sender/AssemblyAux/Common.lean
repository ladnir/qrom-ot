import QromOT.Grouped.Certified.Budget
import QromOT.Grouped.Certified.Context.Word
import QromOT.Grouped.Certified.Reduction.Closed
import QromOT.Grouped.Certified.Reduction.Gate.RunAux.Clean

/-! # X4f/X5f (common): word layout, port facts, caller budgets and the hosted test

Shared by the corrupt-sender (`Sender/Assembly.lean`) and the both-honest
(`HonestSlot/Assembly.lean`) assemblies.

* **Word layout.** The side-input mixtures (`sender_mixture_aux`, `honest_mixture_aux`, audit 3
  A3-C) feed their test family `((tape word, (contextWord k (c k), aux k)), x)`. The reduction
  must know the tester's auxiliary word `z k` (the caller `joint (A k) C (Z k) k (z k)` depends
  on it, `fixedCaller` fixes only its initial state), and the machine needs its own uniform side
  data (column, hybrid set, tape format/budgets). So `aux k = sideAux z side k = (z k, side k)`
  with `side` chosen by the machine (`SlotCore.side`). `slotInput z side c k τ x` is the full
  input word; `callerAux` (`undelimit ∘ dropDelimited ∘ dropDelimited ∘ undelimit`, polynomial
  time) recovers `z k` from it (`callerAux_slotInput`).
* **`SlotPorts`**: the facts about the general ports `E`, `port`, `party`, `raw`, `rwords` that
  the assembly consumes: those of `caller_budget` (normalizations, lend cards, reply caps) and
  `writes` (a programming request word is at least as long as its batch). All hold at the
  concrete four-way instance (`slotPorts_four_way`, `Sender/AssemblyAux/Ports.lean`).
* `SlotCore`: the certified part of a slot machine (register, family, side word, boot,
  certificate, PPT boot, reply bound).
* **`slot_budget`**: advice and polynomial budgets of the joint caller: public evaluations
  (`(E k).count`) and **programmed cells** (`portCost writePrice`, the budget of X4g2's
  `clean_run`). The write budget comes from the caller's query-length clock
  (`port_budget_of_advice` with rate `T k`): every programming request word of the QPT caller has
  at most `T k` bits, and it is at least as long as its batch (`writes`), so the caller programs
  at most `T k * T k` cells.
* `HostedFamily Z O`: closed machine families with private register `O` implementing the imports
  of a fixed caller `Z`.
* **`hosted_test`**: a certified closed family (`DepQPTCertificate … closedWords (imports …)`,
  `IsDepReplyBounded`, a PPT boot) hosted under `fixedCaller A Z z` with the projection
  `callerAux` is a QPT word test with advice whose law on every word `w` is the closed run of the
  machine booted from `w` against the caller at `callerAux w` (`IsQPTWithAdvice.linkInput`,
  `closed_test`).
-/
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1600000
set_option synthInstance.maxSize 4096
namespace QromOT.BatchOT.Grouped.Lattice.Certified
open Cslib Cslib.Quantum Cslib.Crypto Cslib.Probability Cslib.Crypto.Protocols.UC
open Cslib.Crypto.Protocols.UC.Quantum
open Cslib.Crypto.Protocols.UC.Quantum.Computational
open Cslib.Crypto.Protocols.UC.GlobalPort (Stamped Inside)
open Cslib.Crypto.Protocols.UC.ProgrammableRO (Position)
open Cslib.Crypto.Protocols.UC.Quantum.ProgrammableRO (Request held)
open QromOT.BatchOTq QromOT.BatchOT.Grouped.Shape QromOT.BatchOT.Grouped.Shape.Encoding
open QromOT.BatchOT.Global.CertifiedPrefix (closedWords emptyLend)
open FS.Growing FS.Growing.Regev
open Cslib.Encoding (encProd encBits encBool delimit undelimit dropDelimited)
open scoped Classical NNReal
open Turing.MultiTapeTM

/-! ## Word layout -/

/-- **The side input of the mixture** (`aux k` of `sender_mixture_aux`/`honest_mixture_aux`):
the tester's auxiliary word `z k` and the machine's own side word `side k`. -/
def sideAux (z side : ℕ → List Bool) (k : ℕ) : List Bool :=
  encProd encBits encBits (z k, side k)

/-- **The input word of the reduction** on tape word `τ` and sample `x`, as the side-input
mixtures build it: `((τ, (contextWord k (c k), (z k, side k))), x)`. -/
def slotInput (z side : ℕ → List Bool) (c : ∀ k, Context k) (k : ℕ) (τ x : List Bool) :
    List Bool :=
  encProd encBits encBits
    (encProd encBits encBits (τ, encProd encBits encBits (contextWord k (c k), sideAux z side k)), x)

/-- **The caller's auxiliary word** read off an input word. -/
def callerAux (w : List Bool) : List Bool :=
  undelimit (dropDelimited (dropDelimited (undelimit w)))

@[simp] theorem callerAux_slotInput (z side : ℕ → List Bool) (c : ∀ k, Context k) (k : ℕ)
    (τ x : List Bool) : callerAux (slotInput z side c k τ x) = z k := by
  simp only [callerAux, slotInput, sideAux, Cslib.Encoding.encProd_apply, encBits_apply,
    Cslib.Encoding.undelimit_delimit_append, Cslib.Encoding.dropDelimited_delimit_append]

theorem callerAux_ppt : ComputableInPolyTime callerAux encBits encBits :=
  ComputableInPolyTime.undelimit.comp (ComputableInPolyTime.dropDelimited.comp
    (ComputableInPolyTime.dropDelimited.comp ComputableInPolyTime.undelimit))

theorem sideAux_length_poly {z side : ℕ → List Bool}
    (hz : PolynomiallyBounded fun k => (z k).length)
    (hside : PolynomiallyBounded fun k => (side k).length) :
    PolynomiallyBounded fun k => (sideAux z side k).length := by
  simp only [sideAux, length_encProd, encBits_apply]
  exact (((PolynomiallyBounded.const 2).mul hz).add (PolynomiallyBounded.const 1)).add hside

/-! ## Port facts -/

variable {Sid : Type} [Fintype Sid] [DecidableEq Sid]
  (E : ∀ k, (shape k).Encoding Sid) (sid : Sid)

variable (port : SetupPort E)
variable {AQ AR : ℕ → Type} {LA : (k : ℕ) → ℕ → AQ k → Type}
  (external : Presentation (fun k => LA k k) (fun k => netSpec (AQ k) (AR k)))

variable (party : PartyPort)
variable (raw : RawPort realNetwork)
  (rwords : DepWordInterface (fun k => netSpec
    (RoutedNetQ 2 (BatchInput (batch k)) (shape k).Schedule)
    (RoutedNetR (OTOutput (batch k).Output) (Option (shape k).Message))))

open DepWordInterface Computational.Global in
/-- **The port facts the slot assemblies consume** (general `E`, `port`, `party`, `raw`,
`rwords`; all hold at the concrete four-way instance). -/
structure SlotPorts : Prop where
  /-- `caller_budget`: uniform normalization of the party port. -/
  normP : party.words.UniformNormalization
  /-- `caller_budget`: uniform normalization of the setup port. -/
  normG : port.words.UniformNormalization
  /-- `caller_budget`: polynomial lend card of the party port. -/
  cardP : HasLendCard 2 party.words party.card
  /-- `caller_budget`: polynomial lend card of the setup port. -/
  cardG : HasLendCard 2 port.words port.card
  /-- `caller_budget`: one polynomial cap on the replies of `exports` and `imports`. -/
  caps : ∃ cap : ℕ → ℕ, PolynomiallyBounded cap ∧
    (∀ k q r, ((exports (deployment E sid port)
      (boundary (LA := LA) external party)).reply k q r).length ≤ cap k) ∧
    (∀ k q r, ((imports (source E sid port (LA := LA) external party raw rwords)).reply k q r).length
      ≤ cap k)
  /-- The write budget: a programming request word has at least one bit per programmed cell. -/
  writes : ∀ k (c : Cslib.Crypto.Protocols.UC.GlobalPort.Caller (Position Sid 2))
    (w : Cslib.Crypto.Protocols.UC.ProgrammableRO.Writes (shape k).Value),
    w.length ≤ (port.words.request k (c, .program w)).length

/-! ## Caller budgets -/

open DepWordInterface Computational.Global in
/-- **Budgets of the joint caller**: advice for the fixed caller, and polynomial bounds on its
public evaluations (`q`) and on its programmed cells (`limit`, X4g2's write budget). -/
theorem slot_budget
    (ports : SlotPorts E sid port (LA := LA) external party raw rwords)
    (A : Computational.Global.Adversary (deployment E sid port)
      (boundary (LA := LA) external party) realNetwork)
    (hA : (source E sid port (LA := LA) external party raw rwords).Eligible A)
    (C : Finset (Fin 2))
    (Z : Computational.Global.Tester (deployment E sid port) (boundary (LA := LA) external party) C)
    (hZ : (source E sid port (LA := LA) external party raw rwords).Tests A C Z)
    (z : ℕ → List Bool) (hz : PolynomiallyBounded fun k => (z k).length) :
    ∃ adv : QuantumAdvice, (fixedCaller A Z z).IsQPTWithAdvice
        (imports (source E sid port (LA := LA) external party raw rwords))
        (lendSum (lendSum party.lend (realRouted (LA := LA) external party raw rwords).lend) port.lend)
        adv.interleave ∧
      ∃ q limit : ℕ → ℕ, PolynomiallyBounded q ∧ PolynomiallyBounded limit ∧ ∀ k,
        OracleComp.IsCostBounded ((E k).count _)
          (Global.AuthenticatedAbsorb.joint (A k) C (Z k) k (z k)) (q k) ∧
        OracleComp.IsCostBounded (portCost (Direct.writePrice (S := shape k) (Sid := Sid)))
          (Global.AuthenticatedAbsorb.joint (A k) C (Z k) k (z k)) (limit k) := by
  obtain ⟨cap, hcap, fits, fitsI⟩ := ports.caps
  obtain ⟨adv, ha, q, hq, hcost⟩ := caller_budget E sid port external party raw rwords
    ports.normP ports.normG ports.cardP ports.cardG hcap fits fitsI A hA C Z hZ z hz
  obtain ⟨T, hT, h⟩ := port_budget_of_advice ha hcap fitsI z hz
  refine ⟨adv, ha, q, fun k => T k * T k, hq, hT.mul hT, fun k => ⟨(hcost k).1, ?_⟩⟩
  refine h k _ (T k) fun x hx => le_trans ?_ hx
  rcases x with _ | ⟨c, _ | w⟩
  · exact Nat.zero_le _
  · exact Nat.zero_le _
  · exact ports.writes k c w

/-! ## The hosted test -/

/-- Closed machine families with private register `O` implementing the imports of the caller
`Z`. -/
abbrev HostedFamily {J : ℕ → Type} {L R : ∀ k, J k → Type} (_ : DepQEnvironmentOn L R)
    (O : ℕ → Type) :=
  (k : ℕ) → Finset (Fin 0) → QMachine (O k) (fun _ : Empty => Empty) OracleSpec.empty (L k) (R k)

open DepWordInterface Computational.Global in
/-- **The certified part of a slot machine** (shared by the sender and honest obligations): a
closed machine family hosted under `fixedCaller A Z z`, booted from the input word, with the
certificate, PPT boot and reply bound that `IsQPTWithAdvice.linkInput` consumes. -/
structure SlotCore
    (A : Computational.Global.Adversary (deployment E sid port)
      (boundary (LA := LA) external party) realNetwork)
    {C : Finset (Fin 2)}
    (Z : Computational.Global.Tester (deployment E sid port) (boundary (LA := LA) external party) C)
    (z : ℕ → List Bool) : Type 1 where
  /-- The private register of the machine at parameter `k`. -/
  O : ℕ → Type
  /-- It is a register of wires. -/
  [wires : ∀ k, Wires (O k)]
  /-- The machine family: closed (no lent wires, no oracle), implementing the imports of the
  caller (party ⊕ routed real network ⊕ stamped setup). Only `∅ : Finset (Fin 0)` is used. -/
  Mach : HostedFamily (fixedCaller A Z z) O
  /-- The machine's side word at `k` (e.g. codes of the column, the hybrid set and the budgets),
  passed to the boot inside the input word; any word of polynomial length. -/
  side : ℕ → List Bool
  /-- The side word has polynomial length. -/
  side_poly : PolynomiallyBounded fun k => (side k).length
  /-- The boot: the initial state from the whole input word `slotInput z side c k τ x` (tape
  word, context word, caller auxiliary word `z k`, side word, sample). -/
  boot : ∀ k, List Bool → ProbComp (Mach k ∅).State
  /-- The QPT certificate of the family against the caller's imports: word interface
  `closedWords` (nothing) below, `imports (source …)` above, lend `emptyLend` below and the
  imports' lend above. -/
  cert : DepQPTCertificate Mach closedWords
    (imports (source E sid port (LA := LA) external party raw rwords)) emptyLend
    (lendSum (lendSum party.lend (realRouted (LA := LA) external party raw rwords).lend) port.lend)
  /-- The boot followed by the state code of the certificate is PPT in the parameter and the
  input word (`EnvParam.aux`). -/
  hboot : IsPPTOn encEnvParam encBits (fun e =>
    (cert.codec e.secParam ∅).enc <$> boot e.secParam e.aux)
  /-- The machine's replies to the caller are polynomially bounded. -/
  bounded : QMachine.IsDepReplyBounded Mach closedWords
    (imports (source E sid port (LA := LA) external party raw rwords)) emptyLend

attribute [instance] SlotCore.wires

omit [Fintype Sid] [DecidableEq Sid] in
open DepWordInterface Computational.Global in
/-- **A certified closed family hosted under the fixed caller is a QPT word test** whose law on
`w` is the closed run of the machine booted from `w` against the caller at `callerAux w`. -/
theorem hosted_test
    (A : Computational.Global.Adversary (deployment E sid port)
      (boundary (LA := LA) external party) realNetwork)
    {C : Finset (Fin 2)}
    (Z : Computational.Global.Tester (deployment E sid port) (boundary (LA := LA) external party) C)
    (z : ℕ → List Bool) {adv : QuantumAdvice}
    (ha : (fixedCaller A Z z).IsQPTWithAdvice
      (imports (source E sid port (LA := LA) external party raw rwords))
      (lendSum (lendSum party.lend (realRouted (LA := LA) external party raw rwords).lend) port.lend)
      adv)
    (M : SlotCore E sid port (LA := LA) external party raw rwords A Z z) :
    ∃ T : ℕ → List Bool → Game, IsQPTWithAdvice adv.interleave encBool T ∧
      ∀ k w, T k w = ({M.Mach k ∅ with init := M.boot k w} : QMachine _ _ _ _ _).run
        (fixedCaller A Z z k (callerAux w)) ((fixedCaller A Z z).init k (callerAux w)) :=
  closed_test M.boot callerAux
    (DepQEnvironmentOn.IsQPTWithAdvice.linkInput ∅ M.boot callerAux ha M.cert M.hboot
      callerAux_ppt M.bounded)

end QromOT.BatchOT.Grouped.Lattice.Certified
