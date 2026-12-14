import QromOT.Efficiency.Reduction.HonestMachine
import QromOT.Efficiency.Reduction.Dense

namespace QromOT.BatchOT.Global.CertifiedFixed
open Cslib Cslib.Quantum Cslib.Crypto Cslib.Crypto.Protocols.UC Cslib.Crypto.Protocols.UC.Quantum
open Cslib.Crypto.Protocols.UC.Quantum.QMachine.Parallel RoutedOracle
open QromOT.BatchOTq QromOT.BatchOTq.Compact QromOT.BatchOT.FS QromOT.BatchOT.FS.Seeded QromOT.BatchOT.FS.Domains
open QromOT.BatchOT.FS.PassiveReads (OL OR)
open QromOT.BatchOT.FS.ReceiverExchange (InnerL InnerSpec OuterRep)
open QromOT.BatchOTq.Receiver.Rows

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 14000000

variable {P : Params} [Nonempty P.Table] [Nonempty P.Seed] [Nonempty P.OutSeed]
  [Nonempty {Δ : P.L // P.π Δ = 1}] [Nonempty P.Salt] [Nonempty P.Offset] [Nonempty P.OutSalt]

def frozen {O ι J : Type} {LI I : ι → Type} {LE E : J → Type}
    (M : QMachine O LI I LE E) (s : M.State) : QMachine O LI I LE E :=
  { M with init := pure s }

private noncomputable def honestFixedFirst (h : Seeded.Hashes P) (c : Dom4 → ℕ)
    (ct : (seededFour h c).State) := frozen (sFirst h (c .first)) ct.2.1

private noncomputable def honestFixedChal (h : Seeded.Hashes P) (c : Dom4 → ℕ)
    (ct : (seededFour h c).State) := frozen (sChal h (c .challenge)) ct.2.2

private noncomputable def honestFixedMain (h : Seeded.Hashes P) (c : Dom4 → ℕ)
    (ct : (seededFour h c).State) := frozen (sMain h (c .main)) ct.1.1

private noncomputable def honestFixedBind (h : Seeded.Hashes P) (c : Dom4 → ℕ)
    (ct : (seededFour h c).State) := frozen (sBind h (c .packet)) ct.1.2

noncomputable def honestFixedFront (h : Seeded.Hashes P) (c : Dom4 → ℕ)
    (ct : (seededFour h c).State) :=
  pair (honestFixedFirst h c ct) ((ChallengePatch.controller P).comp (honestFixedChal h c ct))

noncomputable def honestFixedCore (h : Seeded.Hashes P) (c : Dom4 → ℕ)
    (ct : (seededFour h c).State) := pair (honestFixedMain h c ct) (honestFixedBind h c ct)

noncomputable def denseFront (t : FixedTables.Tables P) :=
  pair (frozen (Oracles.firstTable P) t.first)
    ((ChallengePatch.controller P).comp (frozen (Oracles.seedTable P) t.challenge))

noncomputable def denseCore (t : FixedTables.Tables P) :=
  pair (frozen (tableMain P) t.main) (frozen (tableBind P) t.bind)

noncomputable def honestFixedTables (h : Seeded.Hashes P) (c : Dom4 → ℕ)
    (ct : (seededFour h c).State) : FixedTables.Tables P :=
  let t := fixedFourTableView h c ct
  ⟨t.1.1,t.1.2,t.2.1,t.2.2⟩

omit [Nonempty P.OutSeed] [Nonempty {Δ : P.L // P.π Δ = 1}] [Nonempty P.Salt] [Nonempty P.Offset] [Nonempty P.OutSalt] in
private theorem fixedFront_dense (h : Seeded.Hashes P) (c : Dom4 → ℕ) (ct : (seededFour h c).State) :
    QMachine.RunEq (honestFixedFront h c ct) (denseFront (honestFixedTables h c ct)) := by
  apply QMachine.Parallel.congr
  · intro W Ref α _ _ _ Y ρ
    apply QMachine.run_eq_of_map (honestFixedFirst h c ct)
      (frozen (Oracles.firstTable P) (honestFixedTables h c ct).first) h.first.hash _ _ Y ρ
    · exact (PMF.pure_map h.first.hash ct.2.1).symm
    · intro q st
      cases q <;> rfl
  · refine QMachine.RunEq.comp (M := honestFixedChal h c ct) (N := frozen (Oracles.seedTable P) (honestFixedTables h c ct).challenge) ?_ (ChallengePatch.controller P)
    intro W Ref α _ _ _ Y ρ
    apply QMachine.run_eq_of_map (honestFixedChal h c ct)
      (frozen (Oracles.seedTable P) (honestFixedTables h c ct).challenge) h.challenge.hash _ _ Y ρ
    · exact (PMF.pure_map h.challenge.hash ct.2.2).symm
    · intro q st
      cases q <;> rfl

omit [Nonempty P.OutSeed] [Nonempty {Δ : P.L // P.π Δ = 1}] [Nonempty P.Salt] [Nonempty P.Offset] [Nonempty P.OutSalt] in
private theorem fixedCore_dense (h : Seeded.Hashes P) (c : Dom4 → ℕ) (ct : (seededFour h c).State) :
    QMachine.RunEq (honestFixedCore h c ct) (denseCore (honestFixedTables h c ct)) := by
  apply QMachine.Parallel.congr
  · intro W Ref α _ _ _ Y ρ
    apply QMachine.run_eq_of_map (honestFixedMain h c ct)
      (frozen (tableMain P) (honestFixedTables h c ct).main)
      (sigmaFamily (fun i => (h.main i).hash)) _ _ Y ρ
    · exact (PMF.pure_map (sigmaFamily (fun i => (h.main i).hash)) ct.1.1).symm
    · intro q st
      cases q <;> rfl
  · intro W Ref α _ _ _ Y ρ
    apply QMachine.run_eq_of_map (honestFixedBind h c ct)
      (frozen (tableBind P) (honestFixedTables h c ct).bind)
      (KeyMemory.packetPolynomial h.enc h.out h.digest) _ _ Y ρ
    · exact (PMF.pure_map (KeyMemory.packetPolynomial h.enc h.out h.digest) ct.1.2).symm
    · intro q st
      cases q <;> rfl

omit [Nonempty P.Table] [Nonempty P.Seed] [Nonempty P.OutSeed]
  [Nonempty {Δ : P.L // P.π Δ = 1}] [Nonempty P.Salt] [Nonempty P.Offset] [Nonempty P.OutSalt] in
theorem front_run_replace {OF OF' OK ιP : Type} [Wires OF] [Wires OF'] [Wires OK]
    {LP EP : ιP → Type} {FC : Closed OF (OL P) (OR P)} {FC' : Closed OF' (OL P) (OR P)}
    (hFC : QMachine.RunEq FC FC') (K : Closed OK (Sum.elim LP (InnerL P)) (EP ⊕ₒ InnerSpec P)) :
    QMachine.RunEq (((withHashes FC).liftRight LP EP).comp K)
      (((withHashes FC').liftRight LP EP).comp K) := by
  intro W Ref α _ _ _ Y ρ
  rw [QMachine.liftRight_comp, QMachine.liftRight_comp]
  refine (QMachine.run_comp_assoc _ _ _ Y ρ).trans ?_
  refine Eq.trans ?_ (QMachine.run_comp_assoc _ _ _ Y ρ).symm
  refine (QMachine.run_comp _ _ Y ρ).trans ?_
  refine Eq.trans ?_ (QMachine.run_comp _ _ Y ρ).symm
  refine (Compact.Interchange.run_grouped LP EP FC K _ _).trans ?_
  refine Eq.trans ?_ (Compact.Interchange.run_grouped LP EP FC' K _ _).symm
  refine (keepRight_run K FC _ _).trans ?_
  refine Eq.trans ?_ (keepRight_run K FC' _ _).symm
  exact (QMachine.Parallel.congr (fun _ _ => rfl) hFC) _ _

private theorem core_run_replace {OB OB' OK : Type} [Wires OB] [Wires OB'] [Wires OK]
    (encS : ProbComp P.EncCoins) (keyS : ProbComp P.KeyCoins) (H : RowHiding P)
    {B : Closed OB (Compact.RoutedLend P) (Compact.RoutedReply P)}
    {B' : Closed OB' (Compact.RoutedLend P) (Compact.RoutedReply P)}
    (hB : QMachine.RunEq B B') (K : Closed OK (fun _ : Sender.KeyQ => Empty) (Sender.KeySpec P)) :
    QMachine.RunEq ((PassiveReduction.withOracle B encS keyS H).comp K)
      ((PassiveReduction.withOracle B' encS keyS H).comp K) := by
  intro W Ref α _ _ _ Y ρ
  refine (QMachine.run_comp_assoc _ _ _ Y ρ).trans ?_
  refine Eq.trans ?_ (QMachine.run_comp_assoc _ _ _ Y ρ).symm
  refine (QMachine.run_comp _ _ Y ρ).trans ?_
  refine Eq.trans ?_ (QMachine.run_comp _ _ Y ρ).symm
  refine (keepRight_run K B _ _).trans ?_
  refine Eq.trans ?_ (keepRight_run K B' _ _).symm
  exact (QMachine.Parallel.congr (fun _ _ => rfl) hB) _ _

noncomputable def denseHonestFront (t : FixedTables.Tables P) :=
  ((withHashes (denseFront t)).liftRight (LP P) (partySpec 2 (BatchInput P) (OTOutput P.Output)))

noncomputable def denseHonestCore (encS : ProbComp P.EncCoins) (keyS : ProbComp P.KeyCoins)
    (H : RowHiding P) (t : FixedTables.Tables P) := PassiveReduction.withOracle (denseCore t) encS keyS H

/-- The mathematical tables of the fixed honest seed are an exact execution
view of its polynomial backends. The seed freezes only table draws. -/
theorem fixedHonest_run_dense (encS : ProbComp P.EncCoins) (keyS : ProbComp P.KeyCoins)
    (H : RowHiding P) (h : Seeded.Hashes P) (c : Dom4 → ℕ) (ct : (seededFour h c).State)
    (ch : CorruptSender.Lattice.Challenge P) :
    let t := honestFixedTables h c ct
    let K := readOnlyInput (ι := Sender.KeyQ) ch
    QMachine.RunEq ((fixedHonestReduction encS keyS H h c ct).comp K)
      ((denseHonestFront t).comp ((denseHonestCore encS keyS H t).comp K)) := by
  intro t K
  let L := ((withHashes (honestFixedFront h c ct)).liftRight (LP P)
    (partySpec 2 (BatchInput P) (OTOutput P.Output)))
  let R := PassiveReduction.withOracle (honestFixedCore h c ct) encS keyS H
  intro W Ref α _ _ _ Y ρ
  have hi : QMachine.RunEq ((fixedHonestReduction encS keyS H h c ct).comp K)
      ((L.comp R).comp K) := by
    intro W Ref α _ _ _ Y ρ
    rw [QMachine.run_eq_bind, QMachine.run_eq_bind]
    simp only [fixedHonestReduction, K, L, R, honestFixedFront, honestFixedCore, withHashes,
      QMachine.comp, QMachine.liftRight, PassiveReduction.withOracle, QMachine.Parallel.keepRight,
      PassiveReads.controller, QMachine.Parallel.pair, honestFixedMain, honestFixedBind,
      honestFixedFirst, honestFixedChal, frozen, ChallengePatch.controller, readOnlyInput,
      ProbComp.eval_bind, ProbComp.eval_pure, PMF.pure_bind, PMF.bind_bind]
    rfl
  refine (hi Y ρ).trans ?_
  refine (QMachine.run_comp_assoc _ _ _ Y ρ).trans ?_
  refine (front_run_replace (fixedFront_dense h c ct) (R.comp K) Y ρ).trans ?_
  exact QMachine.RunEq.comp (core_run_replace encS keyS H (fixedCore_dense h c ct) K) (denseHonestFront t) Y ρ

end QromOT.BatchOT.Global.CertifiedFixed
