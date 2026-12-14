import QromOT.Security.FiatShamir.FSSeededOracles

/-! # Seeded MLWE distinguishers for the four-round sender and passive cases (milestone M3)

All four oracle domains of the two module-LWE tests are seeded: the main table, the packet hash,
the first-message hash and the Fiat–Shamir challenge hash. Each seeded backend stores a uniform
seed as its classical state, drawn at its initialization inside the distinguisher, and answers
coherent queries and classical reads with the hash of that seed. No uniform table is drawn.

* The **main table** is the dependent table over `Σ d, In d` with values `Out d`. Its seed is one
  `PolyHash (In d) (Out d)` seed per subdomain `d` (`sigmaRO`); value types whose cardinality is not
  a prime power are covered by the product of polynomial hashes of `PolyHash`.
* The **packet hash** is M1's `KeyMemory.seededBind`, the polynomial hash over one field.
* The **first-message and challenge hashes** are `PolyHash` backends (`polyRO`).

A domain with at most `Q̂_d` calls gets `2 Q̂_d` coefficients per field component. The call
counts `Q̂_d` are M2's: `senderHat` (`test_domain_queries`) for the sender test and `passiveHat`
(`passive_domain_queries`) for the passive test.

The programmed overlays stay outside the seeded tables: in the sender test the controller
applies `Coins.write` (the backends are plain tables), and in the passive test the challenge
patch controller `ChallengePatch.controller` stays above the seeded challenge table. The cut for
the challenge is below that controller, where one patch call is one seed-table call; the fused
form `ChallengePatch.fused` is not used.

Headlines: `seeded_sender_adv_reference`, `seeded_sender_adv_compact`,
`seeded_passive_adv_reference`, `seeded_passive_adv_compact`. Each is an equality of the
module-LWE advantage of the seeded distinguisher with that of the original one. -/
noncomputable section
namespace QromOT.BatchOT.FS.Seeded
open QromOT.BatchOTq Cslib Cslib.Quantum Cslib.Crypto CorruptSender
open Cslib.Crypto.Protocols.UC Cslib.Crypto.Protocols.UC.Quantum RoutedOracle
open OracleComp (IsCostBounded)
open QromOT.BatchOT.FS.Domains (Dom4 DomainBudget fourCost senderHat passiveHat actCost linked
  test_domain_queries passive_domain_queries)

/-- **The seeded hash functions of the four domains**: one polynomial hash per main subdomain,
M1's packet polynomial (`enc`, `out`, `digest` over the field `F`), and polynomial hashes for the
first message and the challenge. -/
structure Hashes (P : Params) where
  main : ∀ d : Dom, PolyHash (P.In d) (P.Out d)
  F : Type
  [field : Field F]
  [fFintype : Fintype F]
  [fDecEq : DecidableEq F]
  G : Type
  [group : AddGroup G]
  [gFintype : Fintype G]
  [gDecEq : DecidableEq G]
  enc : P.Packet ↪ F
  out : F →+ G
  onto : Function.Surjective out
  digest : G ≃ BitVec P.wb
  first : PolyHash P.Flight1 (BitVec P.wb)
  challenge : PolyHash (Digests P) P.Seed

attribute [instance] Hashes.field Hashes.fFintype Hashes.fDecEq Hashes.group Hashes.gFintype
  Hashes.gDecEq

variable {P : Params}

/-! ### The seeded backends -/

section Backends
variable [Nonempty P.Table] [Nonempty P.Seed]

/-- The seeded main table: `k` coefficients per field component of each subdomain's hash. -/
abbrev sMain (h : Hashes P) (k : ℕ) : Compact.MainOracle P Empty :=
  letI := Compact.mainNonempty P
  letI := Compact.mainDecEq P
  sigmaRO (decode P.Addr) h.main (Compact.mainEnc P) k

/-- The seeded packet hash: M1's backend with `k` field coefficients. -/
abbrev sBind (h : Hashes P) (k : ℕ) : Compact.BindOracle P Empty :=
  KeyMemory.seededBind h.enc h.out h.digest k

/-- The seeded first-message hash. -/
abbrev sFirst (h : Hashes P) (k : ℕ) :=
  polyRO (decode P.Flight1) h.first (Oracles.firstEnc P) k

/-- The seeded challenge table, below the patch controller in the passive test. -/
abbrev sChal (h : Hashes P) (k : ℕ) :=
  polyRO (decode (Digests P)) h.challenge (Oracles.seedEnc P) k

omit [Nonempty P.Seed] in
theorem sMain_within (h : Hashes P) (q : ℕ) :
    RunWithin (sMain h (2 * q)) (Compact.tableMain P) (fun _ => 1) q := by
  let := Compact.mainNonempty P
  let := Compact.mainDecEq P
  exact sigmaRO_within (decode P.Addr) h.main (Compact.mainEnc P) q

omit [Nonempty P.Table] [Nonempty P.Seed] in
theorem sBind_within (h : Hashes P) (q : ℕ) :
    RunWithin (sBind h (2 * q)) (Compact.tableBind P) (fun _ => 1) q := by
  intro W Ref α _ _ _ _ Z hZ ρ
  refine (KeyMemory.seededPacket_run _ _ Z ρ).trans ?_
  refine QromOT.PacketHash.Adaptive.run_reinit_seeded
    (tableRO_local (fun _ : P.Packet => BitVec P.wb) (decode P.Packet) (Compact.bindEnc P))
    (KeyMemory.packetPolynomial_independent h.enc h.out h.onto h.digest (2 * q)) _ ?_ hZ ρ
  rw [ProbComp.eval_map]
  simp only [PMF.pure_map, Equiv.symm_symm, Equiv.prodPUnit_apply]
  exact (PMF.bind_pure_comp _ _).symm

omit [Nonempty P.Table] [Nonempty P.Seed] in
theorem sFirst_within (h : Hashes P) (q : ℕ) :
    RunWithin (sFirst h (2 * q)) (Oracles.firstTable P) (fun _ => 1) q :=
  polyRO_within (decode P.Flight1) h.first (Oracles.firstEnc P) q

omit [Nonempty P.Table] in
theorem sChal_within (h : Hashes P) (q : ℕ) :
    RunWithin (sChal h (2 * q)) (Oracles.seedTable P) (fun _ => 1) q :=
  polyRO_within (decode (Digests P)) h.challenge (Oracles.seedEnc P) q

end Backends

/-! ### The corrupt-sender test -/

section Sender
open KeyMemory
variable [Nonempty P.Table] [Nonempty P.Seed] [Nonempty P.OutSeed]

/-- The four seeded backends of the sender test, with `k d` coefficients for domain `d`. -/
abbrev seededFour (h : Hashes P) (k : Dom4 → ℕ) :=
  QMachine.Parallel.pair (QMachine.Parallel.pair (sMain h (k .main)) (sBind h (k .packet)))
    (QMachine.Parallel.pair (sFirst h (k .first)) (sChal h (k .challenge)))

omit [Nonempty P.OutSeed] in
/-- **The four seeded backends have the law of the four uniform tables** for every caller that
makes at most `Q̂_d` calls of each domain `d`, with `2 Q̂_d` coefficients per component. Four
budgeted replacements, one backend at a time. -/
theorem seededFour_run (h : Hashes P) (Qh : Dom4 → ℕ) {W Ref α : Type} [Wires W] [Fintype Ref]
    [DecidableEq Ref] [Fintype α] (Y : ProbOracleComp (QPorts W (FourL P) (FourR P)) α)
    (hY : ∀ d, IsCostBounded (portCost (fourCost d)) Y (Qh d))
    (ρ : DeviceState (Wires.card W) Ref Unit) :
    (seededFour h (fun d => 2 * Qh d)).run Y ρ = (Oracles.tables P).run Y ρ := by
  have c_main : fourCost (P := P) .main = Sum.elim (Sum.elim (fun _ => 1) fun _ => 0) fun _ => 0 := by
    funext i
    rcases i with (_ | _) | (_ | _) <;> rfl
  have c_packet : fourCost (P := P) .packet = Sum.elim (Sum.elim (fun _ => 0) fun _ => 1) fun _ => 0 := by
    funext i
    rcases i with (_ | _) | (_ | _) <;> rfl
  have c_first : fourCost (P := P) .first = Sum.elim (fun _ => 0) (Sum.elim (fun _ => 1) fun _ => 0) := by
    funext i
    rcases i with (_ | _) | (_ | _) <;> rfl
  have c_chal : fourCost (P := P) .challenge = Sum.elim (fun _ => 0) (Sum.elim (fun _ => 0) fun _ => 1) := by
    funext i
    rcases i with (_ | _) | (_ | _) <;> rfl
  have hm := hY .main
  have hb := hY .packet
  have hf := hY .first
  have hc := hY .challenge
  rw [c_main] at hm
  rw [c_packet] at hb
  rw [c_first] at hf
  rw [c_chal] at hc
  refine ((((sMain_within h (Qh .main)).pair_left _).pair_left _) W Ref α Y hm ρ).trans ?_
  refine ((((sBind_within h (Qh .packet)).pair_right _).pair_left _) W Ref α Y hb ρ).trans ?_
  refine ((((sFirst_within h (Qh .first)).pair_left _).pair_right _) W Ref α Y hf ρ).trans ?_
  exact (((sChal_within h (Qh .challenge)).pair_right _).pair_right _) W Ref α Y hc ρ

/-- The workspace of the seeded sender test: no register for the controller or the backends. -/
abbrev SWork := Empty ⊕ ((Empty ⊕ Empty) ⊕ (Empty ⊕ Empty))

/-- The receiver controller of the key test above the four seeded backends. -/
abbrev seededKernel (keyS : ProbComp P.KeyCoins) (h : Hashes P) (k : Dom4 → ℕ)
    (ch : Lattice.Challenge P) : QMachine.Parallel.Closed SWork (CutLend P) (CutReply P) :=
  (sampleMachine keyS ch).comp (seededFour h k)

/-- Read the challenge once, then run the caller against the seeded kernel. -/
def seededKeyProgram {W : Type} (keyS : ProbComp P.KeyCoins) (h : Hashes P) (k : Dom4 → ℕ)
    (Y : ProbOracleComp (QPorts W (CutLend P) (CutReply P)) Bool) :
    ProbOracleComp (KeyPorts P (W ⊕ SWork)) Bool :=
  readChallenge (fun ch => ((seededKernel keyS h k ch).host W).link Y)

variable [Nonempty P.RowPub] {Q R : Type} {L : ℕ → Q → Type}

/-- **The seeded corrupt-sender key test** with `k d` coefficients per component for domain `d`.
All four seeds are classical states of the backends, drawn at their initialization inside the
program; the workspace holds no oracle register. -/
def seededKeyTest (keyS : ProbComp P.KeyCoins) (h : Hashes P) (k : Dom4 → ℕ)
    (A : SenderSim.RealAdv P Q R L) (Z : Env P Q R L) :
    QEnvironmentOn (Sender.KeyGame P keyS).L (Sender.KeyGame P keyS).spec where
  Reg κ := (Z.Reg κ ⊕ A.Reg κ) ⊕ SWork
  wires _ := inferInstance
  init κ z := zeroExtend (zeroExtend (Z.init κ z) (Wires.card (A.Reg κ))) (Wires.card SWork)
  prog κ z := seededKeyProgram keyS h k (caller A Z κ z)

omit [Nonempty P.RowPub] in
/-- The seeded program has the law of the original program against the key world of every
challenge law, when the controller makes at most `Q̂_d` calls of domain `d` under every
challenge. -/
theorem seededKeyProgram_run {W Ref : Type} [Wires W] [Fintype Ref] [DecidableEq Ref]
    (keyS : ProbComp P.KeyCoins) (κ : ℕ) (law : ProbComp (Lattice.Challenge P)) (h : Hashes P)
    (Qh : Dom4 → ℕ) (Y : ProbOracleComp (QPorts W (CutLend P) (CutReply P)) Bool)
    (hY : ∀ ch d, IsCostBounded (portCost (fourCost d)) (((sampleMachine keyS ch).host W).link Y)
      (Qh d))
    (ψ : DeviceState (Wires.card W) Ref Unit) :
    (Sender.keyWorld P law κ).run (seededKeyProgram keyS h (fun d => 2 * Qh d) Y)
        (zeroExtend ψ (Wires.card SWork)) =
      (Sender.keyWorld P law κ).run (keyProgramC keyS Y) (zeroExtend ψ (Wires.card (Workspace P))) := by
  unfold seededKeyProgram keyProgramC
  rw [readChallenge_run, readChallenge_run]
  apply congrArg (PMF.bind _)
  funext ch
  exact (QMachine.run_comp (sampleMachine keyS ch) (seededFour h fun d => 2 * Qh d) Y ψ).trans <|
    (seededFour_run h Qh _ (hY ch) _).trans <|
      (Oracles.four_run P _ _).symm.trans (QMachine.run_comp _ _ Y ψ).symm

/-- **The seeded sender test has the law of the original test** against the key world of every
challenge law, with `2 Q̂_d` coefficients per component, `Q̂_d = senderHat P Qd qa d`, under the
per-domain budget `Qd` of the linked adversary and environment and its receiver-activation
count `qa`. -/
theorem seededKeyTest_run (keyS : ProbComp P.KeyCoins) (h : Hashes P)
    (A : SenderSim.RealAdv P Q R L) (Z : Env P Q R L) (κ : ℕ) (z : List Bool)
    (law : ProbComp (Lattice.Challenge P)) {Qd : Dom4 → ℕ} {qa : ℕ}
    (hQ : DomainBudget A Z κ z {0} Qd)
    (ha : IsCostBounded (portCost actCost) (linked A Z κ z {0}) qa) :
    let Ds := seededKeyTest keyS h (fun d => 2 * senderHat P Qd qa d) A Z
    let D := KeyMemory.test keyS A Z
    (Sender.keyWorld P law κ).run (Ds κ z) (Ds.init κ z) =
      (Sender.keyWorld P law κ).run (D κ z) (D.init κ z) :=
  seededKeyProgram_run (W := Z.Reg κ ⊕ A.Reg κ) keyS κ law h (senderHat P Qd qa) (caller A Z κ z)
    (fun ch d => test_domain_queries keyS A Z κ z ch hQ ha d)
    (zeroExtend (Z.init κ z) (Wires.card (A.Reg κ)))

end Sender

/-! ### Cost transport for the passive test -/

section PassiveCosts
open Cslib.Crypto.Protocols.UC.Quantum.QMachine.Parallel
open OracleComp (IsCostBoundedPot)

/-- A port cost is zero on private samples. -/
theorem portCost_eq_elim {ι W : Type} {L : ι → Type} (c : ι → ℕ) :
    portCost (LE := L) (WZ := W) c =
      Sum.elim (fun _ => 0) (fun x => portCost (LE := L) (WZ := W) c (.inr x)) := by
  funext x
  rcases x with _ | _ <;> rfl

/-- **Reassociating the ports keeps each call and its cost.** -/
theorem assocCall_cost {ιP ιF ιR W β : Type} {LP EP : ιP → Type} {LF EF : ιF → Type}
    {LR ER : ιR → Type} (cP : ιP → ℕ) (cF : ιF → ℕ) (cR : ιR → ℕ)
    {Y : ProbOracleComp (QPorts W (Sum.elim LP (Sum.elim LF LR)) (EP ⊕ₒ (EF ⊕ₒ ER))) β} {q : ℕ}
    (hY : IsCostBounded (portCost (Sum.elim cP (Sum.elim cF cR))) Y q) :
    IsCostBounded (portCost (Sum.elim (Sum.elim cP cF) cR))
      (ProbOracleComp.simulate (Compact.Interchange.assocCall LP EP LF EF LR ER) Y) q := by
  rw [portCost_eq_elim] at hY ⊢
  refine ProbOracleComp.isCostBounded_simulate ?_ hY
  rintro (op | ⟨p | f | r, e⟩) <;> exact OracleComp.IsCostBounded.query _

variable {P : Params}

/-- **One seed-table call per patch call**: the challenge patch controller links a caller with at
most `q` patch calls into a program with at most `q` calls of the seed table. -/
theorem patch_link {W α : Type} {Z : ProbOracleComp (QPorts W (ChallengePatch.L P) (ChallengePatch.E P)) α}
    {q : ℕ} (hZ : IsCostBounded (portCost fun _ => 1) Z q) :
    IsCostBounded (portCost (LE := ChallengePatch.SeedL P) (WZ := W ⊕ Empty) fun _ => 1)
      (((ChallengePatch.controller P).host W).link Z) q := by
  have h := QMachine.isCostBounded_host_link_of_pot (ChallengePatch.controller P) W
    (c := fun _ => 1) (cI := fun _ => 1) (fun _ => 0) 0 (fun _ => le_rfl) ?_ hZ
  · simpa using h
  · intro p s
    exact (IsCostBoundedPot.of_isCostBounded (m := 0)
      ((((OracleComp.IsCostBounded.query _).bind fun _ => OracleComp.IsCostBounded.query _).bind
        (m := 0) fun _ => .pure _ _)) fun _ => le_rfl).mono (by simp [portCost])

end PassiveCosts

/-! ### The passive test -/

section Passive
open PassiveReads Compact.PassiveReduction
open ReceiverExchange (InnerL InnerSpec OuterRep)
open Cslib.Crypto.Protocols.UC.Quantum.QMachine.Parallel

variable [Nonempty P.Table] [Nonempty P.Seed] [Nonempty P.OutSeed] [Nonempty {Δ : P.L // P.π Δ = 1}]
  [Nonempty P.Salt] [Nonempty P.Offset] [Nonempty P.OutSalt]

/-- The first-message hash and the challenge patch over the seeded challenge table. The patch
controller stays above the seeded table. -/
abbrev seededHashes (h : Hashes P) (kf kc : ℕ) :=
  pair (sFirst h kf) ((ChallengePatch.controller P).comp (sChal h kc))

/-- The four-round passive controller over first-message and challenge backends `FC`. -/
abbrev withHashes {O : Type} (FC : Closed O (OL P) (OR P)) :=
  (PassiveReads.controller P).comp (keepRight FC (InnerL P) (InnerSpec P))

omit [Nonempty P.Table] [Nonempty P.Seed] [Nonempty P.OutSeed] [Nonempty {Δ : P.L // P.π Δ = 1}]
  [Nonempty P.Salt] [Nonempty P.Offset] [Nonempty P.OutSalt] in
/-- **Budgeted replacement of the first-message and challenge backends** below the lifted passive
controller, for every closed machine `K` answering the six-round interface: the
budgeted analogue of `PassiveReads.switch`. -/
theorem withHashes_run {OF OF' OK ιP : Type} [Wires OF] [Wires OF'] [Wires OK] {LP EP : ιP → Type}
    {FC : Closed OF (OL P) (OR P)} {FC' : Closed OF' (OL P) (OR P)}
    {c : Port P.Flight1 ⊕ ChallengePatch.Patch P → ℕ} {q : ℕ} (hFC : RunWithin FC FC' c q)
    (K : Closed OK (Sum.elim LP (InnerL P)) (EP ⊕ₒ InnerSpec P)) {W Ref α : Type} [Wires W]
    [Fintype Ref] [DecidableEq Ref] [Fintype α]
    (Y : ProbOracleComp (QPorts W (Sum.elim LP (CutLend P))
      (EP ⊕ₒ netSpec (RoutedNetQ 2 (BatchInput P) (Query P)) (OuterRep P))) α)
    (hY : IsCostBounded (portCost (Sum.elim (fun _ => 0) (Sum.elim (fun _ => 0) c)))
      ((((PassiveReads.controller P).liftRight LP EP).host W).link Y) q)
    (ρ : DeviceState (Wires.card W) Ref Unit) :
    (((withHashes FC).liftRight LP EP).comp K).run Y ρ =
      (((withHashes FC').liftRight LP EP).comp K).run Y ρ := by
  rw [QMachine.liftRight_comp, QMachine.liftRight_comp]
  refine (QMachine.run_comp_assoc _ _ _ Y ρ).trans ?_
  refine Eq.trans ?_ (QMachine.run_comp_assoc _ _ _ Y ρ).symm
  refine (QMachine.run_comp _ _ Y ρ).trans ?_
  refine Eq.trans ?_ (QMachine.run_comp _ _ Y ρ).symm
  refine (Compact.Interchange.run_grouped LP EP FC K _ _).trans ?_
  refine Eq.trans ?_ (Compact.Interchange.run_grouped LP EP FC' K _ _).symm
  refine (keepRight_run K FC _ _).trans ?_
  refine Eq.trans ?_ (keepRight_run K FC' _ _).symm
  have hc : (Sum.elim (Sum.elim (fun _ => 0) fun _ => 0) c :
      ((ιP ⊕ RoutedNetQ 2 (BatchInput P) (NetQ P)) ⊕ (Port P.Flight1 ⊕ ChallengePatch.Patch P)) → ℕ) =
      Sum.elim (fun _ => 0) c := by
    funext x
    rcases x with (_ | _) | _ <;> rfl
  have h := assocCall_cost _ _ _ hY
  rw [hc] at h
  exact (hFC.pair_right K) _ _ _ _ h _

omit [Nonempty P.Table] [Nonempty P.OutSeed] [Nonempty {Δ : P.L // P.π Δ = 1}] [Nonempty P.Salt]
  [Nonempty P.Offset] [Nonempty P.OutSalt] in
/-- **The compressed first-message and challenge backends are the tables**, the challenge
table below the patch controller. -/
theorem hashes_tables :
    QMachine.RunEq (PassiveReads.compressed P)
      (pair (Oracles.firstTable P) ((ChallengePatch.controller P).comp (Oracles.seedTable P))) :=
  QMachine.Parallel.congr
    (fun Z ψ => run_compressed_eq_table (decode P.Flight1) (Oracles.firstEnc P) Z ψ)
    (QMachine.RunEq.comp (fun Z ψ => run_compressed_eq_table (decode (Digests P)) (Oracles.seedEnc P) Z ψ)
      (ChallengePatch.controller P))

omit [Nonempty P.Table] [Nonempty P.OutSeed] [Nonempty {Δ : P.L // P.π Δ = 1}] [Nonempty P.Salt]
  [Nonempty P.Offset] [Nonempty P.OutSalt] in
/-- **The seeded first-message hash replaces the first-message table** within `Q̂_f` calls. -/
theorem first_within (h : Hashes P) (qf : ℕ) :
    RunWithin (pair (Oracles.firstTable P) ((ChallengePatch.controller P).comp (Oracles.seedTable P)))
      (pair (sFirst h (2 * qf)) ((ChallengePatch.controller P).comp (Oracles.seedTable P)))
      (Sum.elim (fun _ => 1) fun _ => 0) qf :=
  (sFirst_within h qf).symm.pair_left _

omit [Nonempty P.Table] [Nonempty P.OutSeed] [Nonempty {Δ : P.L // P.π Δ = 1}] [Nonempty P.Salt]
  [Nonempty P.Offset] [Nonempty P.OutSalt] in
/-- **The seeded challenge table replaces the challenge table below the patch controller**
within `Q̂_c` patch calls: each patch call is one seed-table call. -/
theorem challenge_within (h : Hashes P) (kf qc : ℕ) :
    RunWithin (pair (sFirst h kf) ((ChallengePatch.controller P).comp (Oracles.seedTable P)))
      (seededHashes h kf (2 * qc)) (Sum.elim (fun _ => 0) fun _ => 1) qc :=
  ((sChal_within h qc).comp (ChallengePatch.controller P) fun _ hZ => patch_link hZ).symm.pair_right _

/-- **Budgeted replacement of the main and packet backends of the passive reduction**, with the
MLWE key world open below the reduction and the four-round execution `I` above it. The backends
and the key world are rearranged into a pair (`keepRight_run`), so the key world stays beside
the replaced backend. -/
theorem withOracle_run {OI OB OB' OK ιE : Type} [Wires OI] [Wires OB] [Wires OB'] [Wires OK]
    {LE E : ιE → Type} (encS : ProbComp P.EncCoins) (keyS : ProbComp P.KeyCoins)
    (H : Receiver.Rows.RowHiding P) (I : QMachine OI (RLend P) (RSpec P) LE E)
    {B : Closed OB (Compact.RoutedLend P) (Compact.RoutedReply P)}
    {B' : Closed OB' (Compact.RoutedLend P) (Compact.RoutedReply P)}
    {c : Port P.Addr ⊕ Port P.Packet → ℕ} {q : ℕ} (hB : RunWithin B B' c q)
    (kW : Closed OK (fun _ : Sender.KeyQ => Empty) (Sender.KeySpec P))
    {W Ref α : Type} [Wires W] [Fintype Ref] [DecidableEq Ref] [Fintype α]
    (Y : ProbOracleComp (QPorts W LE E) α)
    (hY : IsCostBounded (portCost (Sum.elim (fun _ => 0) c))
      (((controller encS keyS H).host _).link ((I.host W).link Y)) q)
    (ρ : DeviceState (Wires.card W) Ref Unit) :
    ((I.comp (withOracle B encS keyS H)).comp kW).run Y ρ =
      ((I.comp (withOracle B' encS keyS H)).comp kW).run Y ρ := by
  refine (QMachine.run_comp_assoc _ _ _ Y ρ).trans ?_
  refine Eq.trans ?_ (QMachine.run_comp_assoc _ _ _ Y ρ).symm
  refine (QMachine.run_comp _ _ Y ρ).trans ?_
  refine Eq.trans ?_ (QMachine.run_comp _ _ Y ρ).symm
  refine (QMachine.run_comp_assoc _ _ _ _ _).trans ?_
  refine Eq.trans ?_ (QMachine.run_comp_assoc _ _ _ _ _).symm
  refine (QMachine.run_comp _ _ _ _).trans ?_
  refine Eq.trans ?_ (QMachine.run_comp _ _ _ _).symm
  refine (keepRight_run kW B _ _).trans ?_
  refine Eq.trans ?_ (keepRight_run kW B' _ _).symm
  exact (hB.pair_right kW) _ _ _ _ hY _

variable [Nonempty P.RowPub] {Q R : Type} {L : ℕ → Q → Type}

/-- The adversary composed with the four-round passive controller over the seeded first-message
hash and the patch controller over the seeded challenge table. -/
def seededInteractive (A : SenderSim.RealAdv P Q R L) (h : Hashes P) (kf kc : ℕ) :
    BatchOTq.RealAdv P Q R L where
  Reg κ := A.Reg κ ⊕ _
  machine κ C := (A κ C).comp (withHashes (seededHashes h kf kc))

/-- The passive reduction over the seeded main table and packet hash. -/
abbrev seededPassiveRed (encS : ProbComp P.EncCoins) (keyS : ProbComp P.KeyCoins)
    (H : Receiver.Rows.RowHiding P) (h : Hashes P) (km kb : ℕ) :=
  withOracle (pair (sMain h km) (sBind h kb)) encS keyS H

/-- The reduction of the seeded passive test, with `k d` coefficients per component for domain
`d`. -/
abbrev seededRed (encS : ProbComp P.EncCoins) (keyS : ProbComp P.KeyCoins)
    (H : Receiver.Rows.RowHiding P) (A : SenderSim.RealAdv P Q R L) (h : Hashes P) (k : Dom4 → ℕ) :=
  Compact.Dispatch.redC keyS (seededInteractive A h (k .first) (k .challenge))
    (fun _ _ => seededPassiveRed encS keyS H h (k .main) (k .packet))

/-- **The seeded passive key test**: the environment linked with the seeded reduction, all four
domains seeded. -/
abbrev seededPassiveTest (encS : ProbComp P.EncCoins) (keyS : ProbComp P.KeyCoins)
    (H : Receiver.Rows.RowHiding P) (A : SenderSim.RealAdv P Q R L) (Z : Env P Q R L) (h : Hashes P)
    (k : Dom4 → ℕ) :=
  Z.linkWith (seededRed encS keyS H A h k) ∅

/-- **The seeded passive test has the law of the original passive test** against the key world
of every challenge law, with `2 Q̂_d` coefficients per component, `Q̂_d = passiveHat P Qd d`,
under the per-domain budget `Qd` of the linked adversary and environment. Main and packet are
replaced first, below the four-round execution with the compressed first-message and challenge
backends (M2's caller), then the first-message and challenge backends. -/
theorem seededPassiveTest_run (encS : ProbComp P.EncCoins) (keyS : ProbComp P.KeyCoins)
    (H : Receiver.Rows.RowHiding P) (A : SenderSim.RealAdv P Q R L) (Z : Env P Q R L) (κ : ℕ)
    (z : List Bool) (law : ProbComp (Lattice.Challenge P)) (h : Hashes P) {Qd : Dom4 → ℕ}
    (hQ : DomainBudget A Z κ z ∅ Qd) :
    let Dp := seededPassiveTest encS keyS H A Z h (fun d => 2 * passiveHat P Qd d)
    let D := PassiveReads.test encS keyS H A Z
    (Sender.keyWorld P law κ).run (Dp κ z) (Dp.init κ z) =
      (Sender.keyWorld P law κ).run (D κ z) (D.init κ z) := by
  obtain ⟨hm, hb, hf, hc⟩ := passive_domain_queries encS keyS H A Z κ z hQ
  intro Dp D
  let party := partySpec 2 (BatchInput P) (OTOutput P.Output)
  let kW := Sender.keyWorld P law κ
  let Ic := ((PassiveReads.interactive A) κ ∅).liftRight (LP P) party
  let Is := ((seededInteractive A h (2 * passiveHat P Qd .first)
    (2 * passiveHat P Qd .challenge)) κ ∅).liftRight (LP P) party
  let Bs := pair (sMain h (2 * passiveHat P Qd .main)) (sBind h (2 * passiveHat P Qd .packet))
  have hsel : Compact.Dispatch.redSel P encS keyS H ∅ = Compact.Dispatch.passiveRed P encS keyS H := by
    simp [Compact.Dispatch.redSel]
  have eD : kW.run (D κ z) (D.init κ z) =
      ((Ic.comp (withOracle (Compact.Dispatch.passiveOracle P) encS keyS H)).comp kW).run
        (Z κ z) (Z.init κ z) := by
    refine (QMachine.run_comp _ _ (Z κ z) (Z.init κ z)).symm.trans ?_
    change ((Ic.comp (Compact.Dispatch.redSel P encS keyS H ∅)).comp kW).run _ _ = _
    rw [hsel]
  have eDp : kW.run (Dp κ z) (Dp.init κ z) =
      ((Is.comp (withOracle Bs encS keyS H)).comp kW).run (Z κ z) (Z.init κ z) :=
    (QMachine.run_comp _ _ (Z κ z) (Z.init κ z)).symm
  rw [eD, eDp]
  -- Costs of M2's bounds in the form of the budgeted steps.
  have c_main : Domains.redCost (P := P) .main =
      Sum.elim (fun _ => 0) (Sum.elim (fun _ => 1) fun _ => 0) := by
    funext i
    rcases i with _ | _ | _ <;> rfl
  have c_packet : Domains.redCost (P := P) .packet =
      Sum.elim (fun _ => 0) (Sum.elim (fun _ => 0) fun _ => 1) := by
    funext i
    rcases i with _ | _ | _ <;> rfl
  have c_first : Domains.liftC (P := P) (Domains.olCost (P := P) .first) =
      Sum.elim (fun _ => 0) (Sum.elim (fun _ => 0) (Sum.elim (fun _ => 1) fun _ => 0)) := by
    funext i
    rcases i with _ | _ | _ | _ <;> rfl
  have c_chal : Domains.liftC (P := P) (Domains.olCost (P := P) .challenge) =
      Sum.elim (fun _ => 0) (Sum.elim (fun _ => 0) (Sum.elim (fun _ => 0) fun _ => 1)) := by
    funext i
    rcases i with _ | _ | _ | _ <;> rfl
  rw [c_main] at hm
  rw [c_packet] at hb
  rw [c_first] at hf
  rw [c_chal] at hc
  -- First-message and challenge, below the seeded passive reduction.
  have split {O : Type} [Wires O] (FC : Closed O (OL P) (OR P)) :
      (((((A κ ∅).comp (withHashes FC)).liftRight (LP P) party).comp
        (withOracle Bs encS keyS H)).comp kW).run (Z κ z) (Z.init κ z) =
      (((withHashes FC).liftRight (LP P) party).comp ((withOracle Bs encS keyS H).comp kW)).run
        (linked A Z κ z ∅) (zeroExtend (Z.init κ z) (Wires.card (A.Reg κ))) := by
    refine (QMachine.run_comp_assoc _ _ _ _ _).trans ?_
    rw [QMachine.liftRight_comp]
    refine (QMachine.run_comp_assoc _ _ _ _ _).trans ?_
    exact QMachine.run_comp _ _ _ _
  have stepC : ((Is.comp (withOracle Bs encS keyS H)).comp kW).run (Z κ z) (Z.init κ z) =
      ((Ic.comp (withOracle Bs encS keyS H)).comp kW).run (Z κ z) (Z.init κ z) := by
    refine (split _).trans ?_
    refine Eq.trans ?_ (split (PassiveReads.compressed P)).symm
    refine (withHashes_run (challenge_within h _ (passiveHat P Qd .challenge)).symm _ _ hc _).trans ?_
    refine (withHashes_run (first_within h (passiveHat P Qd .first)).symm _ _ hf _).trans ?_
    exact withHashes_run (RunWithin.of_runEq (c := fun _ => 0) (q := 0) hashes_tables).symm _ _
      (isCostBounded_of_zero (fun i => by rcases i with _ | _ | ⟨_ | _ | _ | _, _⟩ <;> rfl) _) _
  refine stepC.trans ?_
  -- Main table and packet hash, below the four-round execution with the compressed
  -- first-message and challenge backends.
  have hTab : QMachine.RunEq (pair (Compact.tableMain P) (Compact.tableBind P))
      (Compact.Dispatch.passiveOracle P) := fun Z ψ =>
    (QMachine.Parallel.congr (Compact.main_runEq P) (Compact.bind_runEq P) Z ψ).symm.trans
      (Compact.Dispatch.passiveOracle_run P Z ψ).symm
  refine (withOracle_run encS keyS H Ic ((sBind_within h (passiveHat P Qd .packet)).pair_right _)
    kW (Z κ z) hb _).trans ?_
  refine (withOracle_run encS keyS H Ic ((sMain_within h (passiveHat P Qd .main)).pair_left _)
    kW (Z κ z) hm _).trans ?_
  exact withOracle_run encS keyS H Ic (RunWithin.of_runEq (c := fun _ => 0) (q := 0) hTab) kW (Z κ z)
    (isCostBounded_of_zero (fun i => by rcases i with _ | _ | ⟨_ | _ | _, _⟩ <;> rfl) _) _


end Passive

/-! ### The headlines: equal module-LWE advantage, both profiles -/

section Headlines
open QromOT.BatchOTq.Final.Batch169
variable {Q R : Type} {L : ℕ → Q → Type}

section
local instance : Nonempty reference.Seed := inferInstanceAs (Nonempty Instance.batch169.Seed)
local instance : Nonempty reference.OutSeed := inferInstanceAs (Nonempty Instance.batch169.OutSeed)
local instance : Nonempty reference.Salt := inferInstanceAs (Nonempty Instance.batch169.Salt)
local instance : Nonempty reference.Offset := inferInstanceAs (Nonempty Instance.batch169.Offset)
local instance : Nonempty reference.OutSalt := inferInstanceAs (Nonempty Instance.batch169.OutSalt)
local instance : Nonempty reference.RowPub := inferInstanceAs (Nonempty Instance.batch169.RowPub)
local instance : Nonempty {Δ : reference.L // reference.π Δ = 1} :=
  inferInstanceAs (Nonempty {Δ : Instance.batch169.L // Instance.batch169.π Δ = 1})

/-- **The seeded sender distinguisher, reference profile**: all four domains seeded, with
`2 · senderHat reference Qd qa d` coefficients per component for domain `d`. -/
abbrev DsReference (h : Hashes reference) (Qd : Dom4 → ℕ) (qa : ℕ)
    (A : SenderSim.RealAdv reference Q R L) (Z : Env reference Q R L) :=
  Final.switchDist (seededKeyTest (P := reference) keyS169 h (fun d => 2 * senderHat reference Qd qa d) A Z)

/-- **The seeded passive distinguisher, reference profile**: all four domains seeded, with
`2 · passiveHat reference Qd d` coefficients per component for domain `d`. -/
abbrev DpReference (h : Hashes reference) (Qd : Dom4 → ℕ)
    (A : SenderSim.RealAdv reference Q R L) (Z : Env reference Q R L) :=
  Final.switchDist (seededPassiveTest (P := reference) encS169 keyS169 referenceHiding A Z h
    (fun d => 2 * passiveHat reference Qd d))

/-- **Seeded sender test, reference profile.** Under the per-domain budget `Qd` of the linked
adversary and environment and its receiver-activation count `qa`, the seeded distinguisher has
the module-LWE advantage of the original one. -/
theorem seeded_sender_adv_reference (h : Hashes reference) (A : SenderSim.RealAdv reference Q R L)
    (Z : Env reference Q R L) (κ : ℕ) (z : List Bool) {Qd : Dom4 → ℕ} {qa : ℕ}
    (hQ : DomainBudget A Z κ z {0} Qd)
    (ha : IsCostBounded (portCost actCost) (linked A Z κ z {0}) qa) :
    Final.MLWEGame.adv (DsReference h Qd qa A Z) κ z =
      Final.MLWEGame.adv (Final.switchDist (KeyMemory.test (P := reference) keyS169 A Z)) κ z := by
  let Kd := seededKeyTest (P := reference) keyS169 h (fun d => 2 * senderHat reference Qd qa d) A Z
  let Ko := KeyMemory.test (P := reference) keyS169 A Z
  have run (law : ProbComp KeySwitch.Challenge845) :
      (Final.mlweWorld law κ).run (DsReference h Qd qa A Z κ z) ((DsReference h Qd qa A Z).init κ z) =
        (Final.mlweWorld law κ).run (Final.switchDist Ko κ z) ((Final.switchDist Ko).init κ z) := by
    refine (Final.mlweWorld_run_liftReply law κ (Kd κ z) (Kd.init κ z)).trans ?_
    refine Eq.trans ?_ (Final.mlweWorld_run_liftReply law κ (Ko κ z) (Ko.init κ z)).symm
    apply congrArg (PMF.bind _)
    funext ch
    exact seededKeyTest_run (P := reference) keyS169 h A Z κ z (pure (Final.swK ch)) hQ ha
  unfold QGame.adv
  exact congrArg₂ Game.advantage (run _) (run _)

/-- **Seeded passive test, reference profile.** Under the per-domain budget `Qd` of the linked
adversary and environment, the seeded distinguisher has the module-LWE advantage of the
original one. -/
theorem seeded_passive_adv_reference (h : Hashes reference) (A : SenderSim.RealAdv reference Q R L)
    (Z : Env reference Q R L) (κ : ℕ) (z : List Bool) {Qd : Dom4 → ℕ}
    (hQ : DomainBudget A Z κ z ∅ Qd) :
    Final.MLWEGame.adv (DpReference h Qd A Z) κ z =
      Final.MLWEGame.adv
        (Final.switchDist (PassiveReads.test (P := reference) encS169 keyS169 referenceHiding A Z)) κ z := by
  let Kd := seededPassiveTest (P := reference) encS169 keyS169 referenceHiding A Z h
    (fun d => 2 * passiveHat reference Qd d)
  let Ko := PassiveReads.test (P := reference) encS169 keyS169 referenceHiding A Z
  have run (law : ProbComp KeySwitch.Challenge845) :
      (Final.mlweWorld law κ).run (DpReference h Qd A Z κ z) ((DpReference h Qd A Z).init κ z) =
        (Final.mlweWorld law κ).run (Final.switchDist Ko κ z) ((Final.switchDist Ko).init κ z) := by
    refine (Final.mlweWorld_run_liftReply law κ (Kd κ z) (Kd.init κ z)).trans ?_
    refine Eq.trans ?_ (Final.mlweWorld_run_liftReply law κ (Ko κ z) (Ko.init κ z)).symm
    apply congrArg (PMF.bind _)
    funext ch
    exact seededPassiveTest_run (P := reference) encS169 keyS169 referenceHiding A Z κ z
      (pure (Final.swK ch)) h hQ
  unfold QGame.adv
  exact congrArg₂ Game.advantage (run _) (run _)
end

section
local instance : Nonempty compact.Seed := inferInstanceAs (Nonempty Soft169.profile.Seed)
local instance : Nonempty compact.OutSeed := inferInstanceAs (Nonempty Soft169.profile.OutSeed)
local instance : Nonempty compact.Salt := inferInstanceAs (Nonempty Soft169.profile.Salt)
local instance : Nonempty compact.Offset := inferInstanceAs (Nonempty Soft169.profile.Offset)
local instance : Nonempty compact.OutSalt := inferInstanceAs (Nonempty Soft169.profile.OutSalt)
local instance : Nonempty compact.RowPub := inferInstanceAs (Nonempty Soft169.profile.RowPub)
local instance : Nonempty {Δ : compact.L // compact.π Δ = 1} :=
  inferInstanceAs (Nonempty {Δ : Soft169.profile.L // Soft169.profile.π Δ = 1})

/-- **The seeded sender distinguisher, compact profile**, as `DsReference`. -/
abbrev DsCompact (h : Hashes compact) (Qd : Dom4 → ℕ) (qa : ℕ)
    (A : SenderSim.RealAdv compact Q R L) (Z : Env compact Q R L) :=
  Soft169.Game.switchDist
    (seededKeyTest (P := compact) Soft169.keyS h (fun d => 2 * senderHat compact Qd qa d) A Z)

/-- **The seeded passive distinguisher, compact profile**, as `DpReference`. -/
abbrev DpCompact (h : Hashes compact) (Qd : Dom4 → ℕ)
    (A : SenderSim.RealAdv compact Q R L) (Z : Env compact Q R L) :=
  Soft169.Game.switchDist (seededPassiveTest (P := compact) Soft169.encS Soft169.keyS compactHiding A Z h
    (fun d => 2 * passiveHat compact Qd d))

/-- **Seeded sender test, compact profile**, as `seeded_sender_adv_reference`. -/
theorem seeded_sender_adv_compact (h : Hashes compact) (A : SenderSim.RealAdv compact Q R L)
    (Z : Env compact Q R L) (κ : ℕ) (z : List Bool) {Qd : Dom4 → ℕ} {qa : ℕ}
    (hQ : DomainBudget A Z κ z {0} Qd)
    (ha : IsCostBounded (portCost actCost) (linked A Z κ z {0}) qa) :
    Soft169.Game.MLWEGame.adv (DsCompact h Qd qa A Z) κ z =
      Soft169.Game.MLWEGame.adv
        (Soft169.Game.switchDist (KeyMemory.test (P := compact) Soft169.keyS A Z)) κ z := by
  let Kd := seededKeyTest (P := compact) Soft169.keyS h (fun d => 2 * senderHat compact Qd qa d) A Z
  let Ko := KeyMemory.test (P := compact) Soft169.keyS A Z
  have run (law : ProbComp Soft169.Switch.Challenge845) :
      (Soft169.Game.mlweWorld law κ).run (DsCompact h Qd qa A Z κ z) ((DsCompact h Qd qa A Z).init κ z) =
        (Soft169.Game.mlweWorld law κ).run (Soft169.Game.switchDist Ko κ z)
          ((Soft169.Game.switchDist Ko).init κ z) := by
    refine (Soft169.Game.mlweWorld_run_liftReply law κ (Kd κ z) (Kd.init κ z)).trans ?_
    refine Eq.trans ?_ (Soft169.Game.mlweWorld_run_liftReply law κ (Ko κ z) (Ko.init κ z)).symm
    apply congrArg (PMF.bind _)
    funext ch
    exact seededKeyTest_run (P := compact) Soft169.keyS h A Z κ z (pure (Soft169.Game.swK ch)) hQ ha
  unfold QGame.adv
  exact congrArg₂ Game.advantage (run _) (run _)

/-- **Seeded passive test, compact profile**, as `seeded_passive_adv_reference`. -/
theorem seeded_passive_adv_compact (h : Hashes compact) (A : SenderSim.RealAdv compact Q R L)
    (Z : Env compact Q R L) (κ : ℕ) (z : List Bool) {Qd : Dom4 → ℕ}
    (hQ : DomainBudget A Z κ z ∅ Qd) :
    Soft169.Game.MLWEGame.adv (DpCompact h Qd A Z) κ z =
      Soft169.Game.MLWEGame.adv
        (Soft169.Game.switchDist
          (PassiveReads.test (P := compact) Soft169.encS Soft169.keyS compactHiding A Z)) κ z := by
  let Kd := seededPassiveTest (P := compact) Soft169.encS Soft169.keyS compactHiding A Z h
    (fun d => 2 * passiveHat compact Qd d)
  let Ko := PassiveReads.test (P := compact) Soft169.encS Soft169.keyS compactHiding A Z
  have run (law : ProbComp Soft169.Switch.Challenge845) :
      (Soft169.Game.mlweWorld law κ).run (DpCompact h Qd A Z κ z) ((DpCompact h Qd A Z).init κ z) =
        (Soft169.Game.mlweWorld law κ).run (Soft169.Game.switchDist Ko κ z)
          ((Soft169.Game.switchDist Ko).init κ z) := by
    refine (Soft169.Game.mlweWorld_run_liftReply law κ (Kd κ z) (Kd.init κ z)).trans ?_
    refine Eq.trans ?_ (Soft169.Game.mlweWorld_run_liftReply law κ (Ko κ z) (Ko.init κ z)).symm
    apply congrArg (PMF.bind _)
    funext ch
    exact seededPassiveTest_run (P := compact) Soft169.encS Soft169.keyS compactHiding A Z κ z
      (pure (Soft169.Game.swK ch)) h hQ
  unfold QGame.adv
  exact congrArg₂ Game.advantage (run _) (run _)
end

end Headlines

/-! ### The hypotheses on the hashes are satisfiable -/

/-- **Seeded hashes exist** for every parameter set whose main value types are nonempty: a
`PolyHash` per main subdomain and for the first message and the challenge (`PolyHash.nonempty`),
and M1's packet polynomial over `GF(2^n)` (`KeyMemory.packetHash_satisfiable`). -/
theorem hashes_nonempty (P : Params) [Nonempty P.Seed] (hout : ∀ d, Nonempty (P.Out d)) :
    Nonempty (Hashes P) := by
  classical
  obtain ⟨n, fin, enc, out, onto, ⟨digest⟩⟩ := KeyMemory.packetHash_satisfiable P
  obtain ⟨first⟩ := PolyHash.nonempty P.Flight1 (BitVec P.wb)
  obtain ⟨challenge⟩ := PolyHash.nonempty (Digests P) P.Seed
  exact ⟨{ main := fun d => Classical.choice (PolyHash.nonempty (P.In d) (P.Out d))
           F := GaloisField 2 n
           G := Fin P.wb → ZMod 2
           enc := enc
           out := out
           onto := onto
           digest := digest
           first := first
           challenge := challenge }⟩

/-- A value type with an address is nonempty when the main table is. -/
theorem out_nonempty (P : Params) [Nonempty P.Table] (d : Dom) [Nonempty (P.In d)] :
    Nonempty (P.Out d) :=
  ⟨Classical.ofNonempty (α := P.Table) ⟨d, Classical.ofNonempty⟩⟩

section
open QromOT.BatchOTq.Final.Batch169
local instance : Nonempty reference.Seed := inferInstanceAs (Nonempty Instance.batch169.Seed)
local instance : Nonempty reference.RowPub := inferInstanceAs (Nonempty Instance.batch169.RowPub)

/-- **Seeded hashes exist for the reference profile.** -/
theorem hashes_reference : Nonempty (Hashes reference) := by
  refine hashes_nonempty reference fun d => ?_
  cases d
  all_goals first | infer_instance | exact out_nonempty reference _
end

section
local instance : Nonempty compact.Seed := inferInstanceAs (Nonempty Soft169.profile.Seed)
local instance : Nonempty compact.RowPub := inferInstanceAs (Nonempty Soft169.profile.RowPub)

/-- **Seeded hashes exist for the compact profile.** -/
theorem hashes_compact : Nonempty (Hashes compact) := by
  refine hashes_nonempty compact fun d => ?_
  cases d
  all_goals first | infer_instance | exact out_nonempty compact _
end

end QromOT.BatchOT.FS.Seeded
