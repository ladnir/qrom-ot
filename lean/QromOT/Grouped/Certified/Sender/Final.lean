import QromOT.Grouped.Certified.Sender.Certificate
import QromOT.Grouped.Certified.Sender.BootWords
import QromOT.Grouped.Certified.Reduction.Gate.Scratch
import QromOT.Grouped.Certified.Compile.Programs.Network
import QromOT.Grouped.Certified.Compile.GatherAux.Table

/-! # X4f: the gate-form sender machine from the network program

`sender_machine_of_network hp W …` proves `SenderGateMachine sid external A Z z a B c` (the
statement of the `FourWay.sender_machine` obligation, `Sender/Main.lean`) from X1n's network program
`hp : NetProgram Sid Op` and the word facts `W : SenderWords Sid`.

At budgets `q`, `limit`: the gate family `G` is any (`exists_gateCircuit`), the scratch `p` is
`sender_scratch` at `q`, `limit`. The machine is `senderFamily G sid p` (X4m1's machine), booted by
`bootFrom` from the slot input whose side word is `sideWord (q k) (b, B k, a k) (trueMods Sid k)`
(the format in unary, the slots, then the 24 true modulus words `trueMods`, non-uniform advice
of polynomial length, `sideWord_poly`; `b = (shape k).bits.symm 0`). The certificate is
`senderCert`, the reply bound `family_bounded`, the boot `boot_ppt`; the run is `bootFrom_input` then
`senderMachine_gate_at`, at the lists `rowList k`, `indexList k`.

`sender_machine_closed hboot …` instantiates the network program with X1n's `Compiled.network` at
`netFetch Sid Unit` (the closed form of `NetworkAux/Test.lean`). It has the binders of the obligation
plus the boot word fact `hboot : BootWord Sid` (`Sender/BootWords.lean`, proved by X4b′'s
`bootWord`, `Sender/BootProof.lean`).
The `pair` field of `SenderWords` is `entryPair_words`.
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

/-- A function below a polynomially bounded one is polynomially bounded. -/
theorem polynomiallyBounded_of_le {f g : ℕ → ℕ} (hg : PolynomiallyBounded g) (h : ∀ k, f k ≤ g k) :
    PolynomiallyBounded f := by
  obtain ⟨d, hd⟩ := hg
  exact ⟨d, hd.mono fun k hk => (h k).trans hk⟩

omit [DecidableEq Sid] in
/-- Every true modulus word has at most `gateWidth Sid k + 1` bits. -/
theorem trueMods_length_le (k : ℕ) :
    ∀ m ∈ trueMods Sid k, m.length ≤ gateWidth Sid k + 1 := by
  intro m hm
  simp only [trueMods, List.mem_append, List.mem_ofFn] at hm
  rcases hm with ⟨i, rfl⟩ | ⟨i, rfl⟩
  · rw [Cslib.BinaryField.length_modulusBits (fieldWidth_ne _ _)]
    have := fieldWidth_le (Sid := Sid) k (purposeIndex.symm i)
    omega
  · rw [Cslib.BinaryField.length_modulusBits (foreignWidth_ne _ _)]
    have := foreignWidth_le (Sid := Sid) k (purposeIndex.symm i)
    omega

omit [DecidableEq Sid] in
/-- The framed true modulus words fit in `24 * (2 * (gateWidth Sid k + 1) + 1)` bits. -/
theorem encMods_le (k : ℕ) :
    (encList encBits (trueMods Sid k)).length ≤ 24 * (2 * (gateWidth Sid k + 1) + 1) := by
  rw [Cslib.Encoding.length_encList]
  have hl : (trueMods Sid k).length = 24 := by simp [trueMods]
  have hs := List.sum_le_length_nsmul ((trueMods Sid k).map fun a => (encBits a).length)
    (gateWidth Sid k + 1) (by
      intro x hx
      obtain ⟨m, hm, rfl⟩ := List.mem_map.mp hx
      exact trueMods_length_le k m hm)
  simp only [List.length_map, hl, smul_eq_mul] at hs
  rw [hl]
  nlinarith

omit [DecidableEq Sid] in
/-- The side word with the true moduli has polynomial length. -/
theorem sideWord_poly {q : ℕ → ℕ} (hq : PolynomiallyBounded q) (sl : ℕ → Slots) :
    PolynomiallyBounded fun k => (sideWord (q k) (sl k) (trueMods Sid k)).length := by
  have h : ∀ k, (sideWord (q k) (sl k) (trueMods Sid k)).length ≤
      2 * q k + 1 + (2 * slotCode.width + 1) + 24 * (2 * (gateWidth Sid k + 1) + 1) := by
    intro k
    have hm := encMods_le (Sid := Sid) k
    simp only [sideWord, Cslib.Encoding.encProd_apply, List.length_append,
      Cslib.Encoding.length_delimit, encUnary_apply, List.length_replicate, encBits_apply,
      QromOT.BatchOT.Global.CertifiedPartyUniform.length_word] at hm ⊢
    omega
  refine polynomiallyBounded_of_le ?_ h
  exact ((((PolynomiallyBounded.const 2).mul hq).add (PolynomiallyBounded.const 1)).add
    (PolynomiallyBounded.const _)).add ((PolynomiallyBounded.const 24).mul
      (((PolynomiallyBounded.const 2).mul ((gateWidth_poly Sid).add
        (PolynomiallyBounded.const 1))).add (PolynomiallyBounded.const 1)))

/-- **X4f: the gate-form sender machine**, from X1n's network program `hp` and the word facts
`W`. The binders after `W` are those of the `sender_machine` obligation. -/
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
    side := fun k => sideWord (q k) (sl k) (trueMods Sid k)
    side_poly := sideWord_poly hq sl
    boot := fun k w => pure (bootFrom Sid k w)
    cert := senderCert G sid p external hp W
    hboot := boot_ppt W (k := EnvParam.secParam) (a := EnvParam.aux) (by fun_prop) (by fun_prop)
    bounded := family_bounded G sid p external
    run := fun k t x => ⟨G, rowList k, indexList k, p.eval k, mem_rowList k, mem_indexList k,
      fun cache hc => hpw k sid (nodup_rowList k) (nodup_indexList k) t _ _ _ _ cache hc, by
        show ({senderMachine G sid p 0 k ∅ with init := pure (bootFrom Sid k
            (slotInput z (fun k => sideWord (q k) (sl k) (trueMods Sid k)) c k (tapeWord Sid k (q k) t) x))} :
              QMachine _ _ _ _ _).run _ _ = _
        rw [bootFrom_input z c q sl k t x]
        exact senderMachine_gate_at G sid p 0 t _ _ _ _ _ _⟩ }⟩

/-- **X4f, closed in the network program**: the `sender_machine` obligation from the boot word fact
`hboot` (X4b′, open; `pair` is `entryPair_words`), with X1n's compiled network step as the
program. -/
theorem sender_machine_closed (hboot : BootWord Sid)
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
    (SenderWords.of_boot hboot) hcap control A hA Z hZ z hz a B c

end QromOT.BatchOT.Grouped.Lattice.FourWay
