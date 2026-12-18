import QromOT.Grouped.Certified.Sender.Certificate
import QromOT.Grouped.Certified.Reduction.Gate.Scratch
import QromOT.Grouped.Certified.Compile.Programs.Network
import QromOT.Grouped.Certified.Compile.GatherAux.Table

/-! # X4f: the gate-form sender machine from the network program

`sender_machine_of_network hp W …` proves `SenderGateMachine sid external A Z z a B c` (the
statement of the `FourWay.sender_machine` stub, `Sender/Main.lean`) from X1n's network program
`hp : NetProgram Sid Op` and the word facts `W : SenderWords Sid`.

At budgets `q`, `limit`: the gate family `G` is any (`exists_gateCircuit`), the scratch `p` is
`sender_scratch` at `q`, `limit`. The machine is `senderFamily G sid p` (X4m1's machine), booted by
`bootFrom` from the slot input whose side word is `sideWord (q k) (b, B k, a k)` (the format in
unary, then the slots; `b = (shape k).bits.symm 0`). The certificate is `senderCert`, the reply
bound `family_bounded`, the boot `boot_ppt`; the run is `bootFrom_input` then
`senderMachine_gate_at`, at the lists `rowList k`, `indexList k`.

`sender_machine_closed W …` instantiates the network program with X1n's `Compiled.network` at
`netFetch Sid Unit` (the closed form of `NetworkAux/Test.lean`). It has the binders of the stub
plus the word facts `W : SenderWords Sid` (not yet proved).
-/
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1600000
set_option synthInstance.maxSize 4096
namespace QromOT.BatchOT.Grouped.Lattice.FourWay
open Cslib Cslib.Quantum Cslib.Crypto Cslib.Crypto.Protocols.UC Cslib.Crypto.Protocols.UC.Quantum
open Cslib.Crypto.Protocols.UC.Quantum.Computational
open QromOT.BatchOTq QromOT.BatchOT.Grouped.Shape QromOT.BatchOT.Grouped.Shape.Encoding
open FS.Growing FS.Growing.Regev Certified
open scoped Classical
open QromOT.BatchOT.Grouped.Lattice.Certified.Seeded
open QromOT.BatchOT.Grouped.Lattice.Certified.Gate QromOT.BatchOT.Grouped.Lattice.Certified.SenderMachine
open QromOT.BatchOT.Grouped.Lattice.Certified.SenderCert
open Turing.MultiTapeTM

variable {Sid : Type} [Global.Session Sid] [DecidableEq Sid] (sid : Sid)

variable {AQ AR : ℕ → Type} {LA : (k : ℕ) → ℕ → AQ k → Type}
  (external : Presentation (fun k => LA k k) (fun k => netSpec (AQ k) (AR k)))

/-- The side word has polynomial length. -/
theorem sideWord_poly {q : ℕ → ℕ} (hq : PolynomiallyBounded q) (sl : ℕ → Slots) :
    PolynomiallyBounded fun k => (sideWord (q k) (sl k)).length := by
  have h : (fun k => (sideWord (q k) (sl k)).length) =
      fun k => 2 * q k + 1 + slotCode.width := by
    funext k
    rw [sideWord, Cslib.Encoding.encProd_apply, List.length_append, Cslib.Encoding.length_delimit,
      encUnary_apply, List.length_replicate, encBits_apply,
      QromOT.BatchOT.Global.CertifiedPartyUniform.length_word]
  rw [h]
  exact (((PolynomiallyBounded.const 2).mul hq).add (PolynomiallyBounded.const 1)).add
    (PolynomiallyBounded.const _)

/-- **X4f: the gate-form sender machine**, from X1n's network program `hp` and the word facts
`W`. The binders after `W` are those of the `sender_machine` stub. -/
theorem sender_machine_of_network {Op : Type} [DecidableEq Op] [Finite Op]
    (hp : NetProgram Sid Op) (W : SenderWords Sid)
    {cap : ℕ → ℕ} (_hcap : PolynomiallyBounded cap)
    (_control : ∀ k q r, (external.words.reply k q r).length ≤ cap k)
    (A : Computational.Global.Adversary (deployment encoding sid setupPort)
      (boundary (LA := LA) external partyPort) realNetwork)
    (_hA : (source encoding sid setupPort (LA := LA) external partyPort rawReal routedReal).Eligible A)
    (Z : Computational.Global.Tester (deployment encoding sid setupPort)
      (boundary (LA := LA) external partyPort) {0})
    (_hZ : (source encoding sid setupPort (LA := LA) external partyPort rawReal routedReal).Tests
      A {0} Z)
    (z : ℕ → List Bool) (_hz : PolynomiallyBounded fun k => (z k).length)
    (a : ∀ k, (shape k).A) (B : ∀ k, Finset (shape k).A) (c : ∀ k, Context k) :
    SenderGateMachine sid external A Z z a B c := by
  intro q limit hq hlimit _ _
  obtain ⟨G⟩ := exists_gateCircuit (Sid := Sid)
  obtain ⟨budget⟩ := circuitBudget G
  obtain ⟨p, hpw⟩ := sender_scratch budget hq hlimit
  let sl : ℕ → Slots := fun k => ((shape k).bits.symm 0, B k, a k)
  exact ⟨{
    O := fun k => Fin (p.eval k)
    Mach := senderFamily G sid p
    side := fun k => sideWord (q k) (sl k)
    side_poly := sideWord_poly hq sl
    boot := fun k w => pure (bootFrom Sid k w)
    cert := senderCert G sid p external hp W
    hboot := boot_ppt W (k := EnvParam.secParam) (a := EnvParam.aux) (by fun_prop) (by fun_prop)
    bounded := family_bounded G sid p external
    run := fun k t x => ⟨G, rowList k, indexList k, p.eval k, mem_rowList k, mem_indexList k,
      fun cache hc => hpw k sid (nodup_rowList k) (nodup_indexList k) t _ _ _ _ cache hc, by
        show ({senderMachine G sid p 0 k ∅ with init := pure (bootFrom Sid k
            (slotInput z (fun k => sideWord (q k) (sl k)) c k (tapeWord Sid k (q k) t) x))} :
              QMachine _ _ _ _ _).run _ _ = _
        rw [bootFrom_input z c q sl k t x]
        exact senderMachine_gate_at G sid p 0 t _ _ _ _ _ _⟩ }⟩

/-- **X4f, closed in the network program**: the `sender_machine` stub from the word facts `W`, with
X1n's compiled network step as the program. -/
theorem sender_machine_closed (W : SenderWords Sid)
    {cap : ℕ → ℕ} (hcap : PolynomiallyBounded cap)
    (control : ∀ k q r, (external.words.reply k q r).length ≤ cap k)
    (A : Computational.Global.Adversary (deployment encoding sid setupPort)
      (boundary (LA := LA) external partyPort) realNetwork)
    (hA : (source encoding sid setupPort (LA := LA) external partyPort rawReal routedReal).Eligible A)
    (Z : Computational.Global.Tester (deployment encoding sid setupPort)
      (boundary (LA := LA) external partyPort) {0})
    (hZ : (source encoding sid setupPort (LA := LA) external partyPort rawReal routedReal).Tests
      A {0} Z)
    (z : ℕ → List Bool) (hz : PolynomiallyBounded fun k => (z k).length)
    (a : ∀ k, (shape k).A) (B : ∀ k, Finset (shape k).A) (c : ∀ k, Context k) :
    SenderGateMachine sid external A Z z a B c :=
  sender_machine_of_network sid external
    (Compiled.network (netFetch Sid Unit) ((tableFetch_orders Sid).comap _ _ _) NetIndex.k_ppt
      NetIndex.C NetIndex.C_ppt NetIndex.q NetIndex.q_ppt NetIndex.mem NetIndex.mem_ppt)
    W hcap control A hA Z hZ z hz a B c

end QromOT.BatchOT.Grouped.Lattice.FourWay
