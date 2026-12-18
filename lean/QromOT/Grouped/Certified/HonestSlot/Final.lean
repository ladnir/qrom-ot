import QromOT.Grouped.Certified.HonestSlot.Certificate
import QromOT.Grouped.Certified.HonestSlot.Words
import QromOT.Grouped.Certified.HonestSlot.FinalAux.Programs
import QromOT.Grouped.Certified.HonestSlot.AssemblyAux.Machine
import QromOT.Grouped.Certified.Reduction.Gate.Scratch

/-! # X5f: the honest-slot machine from the programs

* `honest_machine_of_programs P H …`: the statement of the `FourWay.honest_machine` obligation
  (`HonestSlot/Main.lean`) from the lazy programs `P : LazyPrograms Sid (DeviceOperation ⊕ Empty)`
  and the word facts `H : ∀ fake, HonestWords Sid fake`; the binders after `H` are the obligation's.
* `honest_machine_closed hboot …`: the same at the closed programs `lazyPrograms Sid _`
  (`FinalAux/Programs.lean`) and X5w's step words `honest_step_words`, so only
  `hboot : HonestBootWords Sid` (the boot state word is uniform polynomial time) remains in front
  of the obligation's binders. The table words and the static normalization are proved.

At budgets `q`, `limit`: the gate family `G` is any (`exists_gateCircuit`), the scratch `w` is
`honest_scratch` at `q`, `limit`. The machine is X5m1's `honestMachine G sid w fake`, booted by
`honestBoot`, with side word `sideWord Sid (q k) k` (the tape format `q k` in unary and the 24 true
modulus words: non-uniform advice, audit 4, fix (b); polynomially long, `sideWord_poly`). The
certificate is `honestCert`, the reply bound
`honest_bounded`, the boot `honest_hboot`; the run is `honestMachine_run` at `joint_allowed … ∅`
and the write budget.
-/
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1600000
set_option synthInstance.maxSize 4096
namespace QromOT.BatchOT.Grouped.Lattice.FourWay
open Cslib Cslib.Quantum Cslib.Crypto Cslib.Crypto.Protocols.UC Cslib.Crypto.Protocols.UC.Quantum
open Cslib.Crypto.Protocols.UC.Quantum.Computational
open QromOT.BatchOTq QromOT.BatchOT.Grouped.Shape QromOT.BatchOT.Grouped.Shape.Encoding
open QromOT.BatchOT.Grouped.Lattice.Certified
open QromOT.BatchOT.Grouped.Lattice.Certified.Seeded
open QromOT.BatchOT.Grouped.Lattice.Certified.Gate
open QromOT.BatchOT.Grouped.Lattice.Certified.SenderMachine
open QromOT.BatchOT.Grouped.Lattice.Certified.HonestSlotMachine
open QromOT.BatchOT.Grouped.Lattice.Certified.HonestCert
open FS.Growing FS.Growing.Regev

variable {Sid : Type} [Global.Session Sid] [DecidableEq Sid] (sid : Sid)

variable {AQ AR : ℕ → Type} {LA : (k : ℕ) → ℕ → AQ k → Type}
  (external : Presentation (fun k => LA k k) (fun k => netSpec (AQ k) (AR k)))

/-- **X5f: the honest-slot machine**, from the lazy programs `P` and the word facts `H`. The
binders after `H` are those of the `honest_machine` obligation. -/
theorem honest_machine_of_programs (P : LazyPrograms Sid (DeviceOperation ⊕ Empty))
    (H : ∀ fake, HonestWords Sid fake)
    {cap : ℕ → ℕ} (_hcap : PolynomiallyBounded cap)
    (_control : ∀ k q r, (external.words.reply k q r).length ≤ cap k)
    (A : Computational.Global.Adversary (deployment encoding sid setupPort)
      (boundary (LA := LA) external partyPort) realNetwork)
    (_hA : (source encoding sid setupPort (LA := LA) external partyPort rawReal routedReal).Eligible A)
    (Z : Computational.Global.Tester (deployment encoding sid setupPort)
      (boundary (LA := LA) external partyPort) ∅)
    (_hZ : (source encoding sid setupPort (LA := LA) external partyPort rawReal routedReal).Tests
      A ∅ Z)
    (z : ℕ → List Bool) (_hz : PolynomiallyBounded fun k => (z k).length)
    (fake : Bool) (c : ∀ k, Context k) :
    HonestMachine encoding sid setupPort (LA := LA) external partyPort rawReal routedReal
      A Z z fake c := by
  intro q limit hq hlimit _ hwrite
  obtain ⟨G⟩ := exists_gateCircuit Sid
  obtain ⟨budget⟩ := circuitBudget G
  obtain ⟨w, hpw⟩ := honest_scratch budget hq hlimit
  exact ⟨{
    O := fun k => Fin (w.eval k)
    Mach := fun k C => honestMachine G sid w fake k C
    side := fun k => sideWord Sid (q k) k
    side_poly := sideWord_poly Sid hq
    boot := fun k x => honestBoot Sid k x
    cert := honestCert G sid w fake external (H fake) P
    hboot := honest_hboot G sid w fake external (H fake) P
    bounded := honest_bounded G sid w fake external
    run := fun k t x => honestMachine_run G sid w fake (z := z) (c := c)
      (side := fun k => sideWord Sid (q k) k) (fun _ => rfl) k t x
      (fun cache hc => hpw k sid (nodup_rowList k) (nodup_indexList k) t _ cache hc)
      (joint_allowed (encoding (Sid := Sid) k) sid ∅ (A k) (Z k) k (z k)) (hwrite k) _ }⟩

/-- **X5f at the closed programs**: the `honest_machine` obligation's binders after the boot word fact
`hboot` (no program argument: `lazyPrograms Sid (DeviceOperation ⊕ Empty)`; the step words are
X5w's `honest_step_words`). -/
theorem honest_machine_closed (hboot : HonestBootWords Sid)
    {cap : ℕ → ℕ} (hcap : PolynomiallyBounded cap)
    (control : ∀ k q r, (external.words.reply k q r).length ≤ cap k)
    (A : Computational.Global.Adversary (deployment encoding sid setupPort)
      (boundary (LA := LA) external partyPort) realNetwork)
    (hA : (source encoding sid setupPort (LA := LA) external partyPort rawReal routedReal).Eligible A)
    (Z : Computational.Global.Tester (deployment encoding sid setupPort)
      (boundary (LA := LA) external partyPort) ∅)
    (hZ : (source encoding sid setupPort (LA := LA) external partyPort rawReal routedReal).Tests
      A ∅ Z)
    (z : ℕ → List Bool) (hz : PolynomiallyBounded fun k => (z k).length)
    (fake : Bool) (c : ∀ k, Context k) :
    HonestMachine encoding sid setupPort (LA := LA) external partyPort rawReal routedReal
      A Z z fake c :=
  honest_machine_of_programs sid external (lazyPrograms Sid _)
    (fun fake => ⟨hboot, honest_step_words Sid fake⟩) hcap control A hA Z hZ z hz fake c

end QromOT.BatchOT.Grouped.Lattice.FourWay
