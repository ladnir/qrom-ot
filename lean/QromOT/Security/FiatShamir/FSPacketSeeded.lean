import QromOT.Security.FiatShamir.FSPacketHashTest
import QromOT.Security.FiatShamir.PacketHashAdaptive
import QromOT.Security.FiatShamir.SeededImports

/-! # Adaptive replacement of the packet hash in the corrupt-sender MLWE test

The four uniform tables behind the corrupt-sender controller form a table-local
machine for the packet table (`tablesLocal`): a packet query is one local XOR gate,
a classical packet read is one table read, and the other three domains act on the
rest of the state only. The controller makes at most `q + 2` packet calls when its
caller makes `q` (`linked_packet_queries`). So the generic replacement
(`QromOT.PacketHash.Adaptive.run_reinit_seeded`) swaps the uniform packet table for
the polynomial hash of a uniform seed of `2 (q + 2)` field elements, for adaptive
measurements, classical reads, coherent queries and an entangled reference.

`seededTest` is the corrupt-sender key test with the packet backend replaced by
`seededPacket`: its seed of `k` field elements is that backend's classical state,
drawn by its `init` inside the distinguisher's program. The other three domains
keep the compressed oracles of `test`. The headlines `seeded_packet_adv_reference`
and `seeded_packet_adv_compact` give equality of the module-LWE advantage of the
switched distinguishers. They are proved as equality of the output laws under every
challenge law, so in the real and uniform worlds, with the fallback challenge of a
singular pivot included. -/
noncomputable section
namespace QromOT.BatchOT.FS.KeyMemory
open QromOT.BatchOTq Cslib Cslib.Quantum Cslib.Quantum.CompressedOracle CorruptSender
open Cslib.Crypto.Protocols.UC Cslib.Crypto.Protocols.UC.Quantum RoutedOracle
open Cslib.Crypto.Protocols.UC.Quantum.OracleHistory Cslib.Quantum.TableRegister
open Cslib.Quantum.PurifiedOracle
open OracleComp (IsCostBounded)
open QromOT.PacketHash.Adaptive (reinit run_reinit_seeded)

/-! ### Table-free steps -/

section Gates
variable {X : Type} [Fintype X] {Val : X → Type} {W β γ : Type}

/-- A program that never touches the table is gate-level table-local with no queries,
and its family of results is constant. -/
theorem gatesTableLocal_free (p : ProbOracleComp (ClosedPorts W) β) :
    GatesTableLocal Val (fun b => ∃ c, ∀ T, b T = c) 0 fun _ => p := by
  induction p using PFunctor.FreeM.rec with
  | pure a => exact .ret (fun _ => a) ⟨a, fun _ => rfl⟩
  | liftBind qq cont ih =>
    rcases qq with k | (⟨k, w, U | _⟩ | ⟨i, _⟩)
    · exact .sample k (fun _ i => cont i) fun i => ih i
    · exact .same w U (fun _ x => cont x) (ih ())
    · exact .measure w (fun _ x => cont x) fun x => ih x
    · exact i.elim

/-- A table-free program followed by a table-dependent relabelling of its result. -/
theorem gatesTableLocal_const_map {P' : (Table Val → γ) → Prop}
    (p : ProbOracleComp (ClosedPorts W) β) (g : Table Val → β → γ) (h : ∀ c, P' fun T => g T c) :
    GatesTableLocal Val P' 0 fun T => g T <$> p := by
  have eqn : (fun T => g T <$> p) = fun T => p >>= fun c => pure (g T c) :=
    funext fun T => map_eq_bind_pure_comp _ _ _
  rw [eqn]
  refine GatesTableLocal.bind (q₂ := 0) (Y := fun _ => p) (g := fun T c => pure (g T c))
    (gatesTableLocal_free p) ?_
  rintro b ⟨c, hc⟩
  simp only [hc]
  exact .ret _ (h c)

end Gates

variable {P : Params}

/-! ### The four tables are table-local in the packet table -/

/-- Move the packet table out of the state of the four tables. -/
def packetSplit (A B C : Type) : (A × B) × C ≃ B × (A × C) where
  toFun s := (s.1.2, s.1.1, s.2)
  invFun p := ((p.2.1, p.1), p.2.2)
  left_inv _ := rfl
  right_inv _ := rfl

/-- The packet gates and reads of the table oracle: one local query or one read. -/
theorem bindHandleLocal (qb : Port P.Packet) :
    GatesTableLocal (fun _ : P.Packet => BitVec P.wb) (fun b => ∃ y, ∀ T, b T = (y, T)) 1
      fun T => ((Compact.tableBind P).handle qb).run T := by
  cases qb with
  | query S =>
    exact .query (q := 0) Function.Embedding.inr
      (fun T => xorGate (typedTableAnswer (Compact.bindEnc P) (routedAddr (decode P.Packet) S) T))
      (addrProj (b := P.wb) (routedAddr (decode P.Packet) S))
      (isLocalKraus_xorGate_decode (routedAddr (decode P.Packet) S)
        (fun x v => Compact.bindEnc P x v) (fun _ _ => false)
        (fun T => typedTableAnswer (Compact.bindEnc P) (routedAddr (decode P.Packet) S) T)
        fun T s => by
          unfold typedTableAnswer
          cases routedAddr (decode P.Packet) S s <;> rfl)
      (fun T _ => pure ((), T)) (.ret _ ⟨(), fun _ => rfl⟩)
  | read x =>
    exact .read (q := 0) x (fun v T => pure (v, T)) fun v => .ret _ ⟨v, fun _ => rfl⟩

section Tables
variable [Nonempty P.Table] [Nonempty P.Seed]

/-- The three other tables, the rest of the state. -/
abbrev OtherTables (P : Params) [Nonempty P.Table] [Nonempty P.Seed] :=
  (Compact.tableMain P).State × (Oracles.twoTables P).State

/-- The independent law of the three other tables. -/
def otherLaw : PMF (OtherTables P) :=
  (Oracles.twoTables P).init.eval.bind fun b => (Compact.tableMain P).init.eval.map fun a => (a, b)

theorem tablesWithPacket_init (draw : ProbComp P.BindTable) :
    (tablesWithPacket draw).init.eval =
      draw.eval.bind fun T => (otherLaw (P := P)).map fun r => (packetSplit _ _ _).symm (T, r) := by
  simp only [tablesWithPacket, otherLaw, Compact.Parallel.pair, ProbComp.eval_bind,
    ProbComp.eval_pure, PMF.bind_bind, PMF.pure_bind, PMF.map_bind, PMF.map_comp]
  rw [PMF.bind_comm]
  refine congrArg _ (funext fun T => congrArg _ (funext fun b => ?_))
  rw [← PMF.bind_pure_comp]
  rfl

/-- **The four tables are table-local in the packet table**, with one query or read
per packet call and none for the other three domains. -/
theorem tablesLocal :
    HandlerTableLocal (Oracles.tables P) (Val := fun _ : P.Packet => BitVec P.wb)
      (OtherTables P) (packetSplit _ _ _) (otherLaw (P := P)) (packetCost (P := P)) where
  init := by
    have h := tablesWithPacket_init (P := P) (ProbComp.uniform P.BindTable)
    rw [ProbComp.eval_uniform] at h
    exact h
  handle := by
    rintro ((qm | qb) | qx) ⟨a, b⟩
    · show GatesTableLocal _ _ _ fun T => (fun (x : _ × _) => (x.1, x.2, b)) <$>
        ProbOracleComp.simulate (wireMap _) ((fun (x : _ × _) => (x.1, x.2, T)) <$>
          ProbOracleComp.simulate (wireMap _) (((Compact.tableMain P).handle qm).run a))
      refine ((gatesTableLocal_const_map (Val := fun _ : P.Packet => BitVec P.wb)
        (P' := fun c => ∃ y a', ∀ T, c T = (y, a', T)) _
        (fun T (x : _ × _) => (x.1, x.2, T)) ?_).simulate_wireMap _).map
          (fun (x : _ × _) => (x.1, x.2, b)) ?_
      · intro c
        exact ⟨c.1, c.2, fun _ => rfl⟩
      · rintro c ⟨y, a', hy⟩
        exact ⟨y, (a', b), fun T => congrArg (fun x => (x.1, x.2, b)) (hy T)⟩
    · refine ((((bindHandleLocal qb).simulate_wireMap _).map (fun x => (x.1, a, x.2))
        (P' := fun c => ∃ y, ∀ T, c T = (y, a, T)) ?_).simulate_wireMap _).map
          (fun x => (x.1, x.2, b)) ?_
      · rintro c ⟨y, hy⟩
        exact ⟨y, fun T => congrArg (fun x => (x.1, a, x.2)) (hy T)⟩
      · rintro c ⟨y, hy⟩
        exact ⟨y, (a, b), fun T => congrArg (fun x => (x.1, x.2, b)) (hy T)⟩
    · show GatesTableLocal _ _ _ fun T => (fun (x : _ × _) => (x.1, (a, T), x.2)) <$>
        ProbOracleComp.simulate (wireMap _) (((Oracles.twoTables P).handle qx).run b)
      refine gatesTableLocal_const_map (Val := fun _ : P.Packet => BitVec P.wb) _
        (fun T (x : _ × _) => (x.1, (a, T), x.2)) ?_
      intro c
      exact ⟨c.1, (a, c.2), fun _ => rfl⟩

/-- The packet-table experiment with a `2 (q + 2)`-wise independent table equals the
experiment with a uniform table, for every caller of the controller with at most `q`
packet calls and every challenge law. -/
theorem packetTrial_seeded {W Ref D : Type} [Wires W] [Fintype Ref] [DecidableEq Ref]
    [Nonempty P.OutSeed] [Fintype D] [Nonempty D] (keyS : ProbComp P.KeyCoins)
    (law : ProbComp (Lattice.Challenge P)) {q : ℕ} {H : D → P.BindTable}
    (ind : Cslib.Probability.IsKWiseIndependentHash (2 * (q + 2)) H)
    (Y : ProbOracleComp (QPorts W (CutLend P) (CutReply P)) Bool)
    (hY : IsCostBounded (portCost bindCost) Y q) (ψ : DeviceState (Wires.card W) Ref Unit) :
    packetTrial keyS law (H <$> ProbComp.uniform D) Y ψ =
      packetTrial keyS law (ProbComp.uniform _) Y ψ := by
  apply congrArg (PMF.bind _)
  funext ch
  have hinit : (tablesWithPacket (H <$> ProbComp.uniform D)).init.eval =
      (ProbComp.uniform D).eval.bind fun c =>
        (otherLaw (P := P)).map fun r => (packetSplit _ _ _).symm (H c, r) := by
    rw [tablesWithPacket_init, ProbComp.eval_map, PMF.bind_map]
    rfl
  exact run_reinit_seeded (tablesLocal (P := P)) ind _ hinit
    (linked_packet_queries keyS ch Y hY) _

end Tables

/-! ### The seeded test -/

/-- The private register of the seeded test: the compressed oracles of the main,
first-message and challenge domains. The seeded packet backend has no register. -/
abbrev SeededWorkspace (P : Params) := Empty ⊕
  (ROWires P.Addr P.w ⊕ Empty) ⊕
  (ROWires P.Flight1 P.wb ⊕ ROWires (Digests P) (bits P.Seed))

variable {F G : Type} [Field F] [Fintype F] [DecidableEq F] [AddGroup G]

/-- The packet backend holding a seed of `k` field elements, drawn uniformly at its
initialization, and answering every packet call with the polynomial hash. -/
def seededBind (enc : P.Packet ↪ F) (out : F →+ G) (digest : G ≃ BitVec P.wb) (k : ℕ) :
    Compact.BindOracle P Empty :=
  seededPacket (ProbComp.uniform (Fin k → F)) (packetPolynomial enc out digest (k := k))

variable [Nonempty P.Table] [Nonempty P.Seed] [Nonempty P.OutSeed]

/-- The four backends of the seeded test. -/
abbrev seededBackend (enc : P.Packet ↪ F) (out : F →+ G) (digest : G ≃ BitVec P.wb) (k : ℕ) :=
  Compact.Parallel.pair (Compact.Parallel.pair (Compact.compressedMain P) (seededBind enc out digest k))
    (Oracles.twoCompressed P)

/-- The controller of the original test above the seeded backends. -/
abbrev seededKernel (keyS : ProbComp P.KeyCoins) (enc : P.Packet ↪ F) (out : F →+ G)
    (digest : G ≃ BitVec P.wb) (k : ℕ) (ch : Lattice.Challenge P) :
    Compact.Parallel.Closed (SeededWorkspace P) (CutLend P) (CutReply P) :=
  (sampleMachine keyS ch).comp (seededBackend enc out digest k)

/-- Read the challenge once, then run the caller against the seeded kernel. -/
def seededProgram {W : Type} (keyS : ProbComp P.KeyCoins) (enc : P.Packet ↪ F) (out : F →+ G)
    (digest : G ≃ BitVec P.wb) (k : ℕ)
    (Y : ProbOracleComp (QPorts W (CutLend P) (CutReply P)) Bool) :
    ProbOracleComp (KeyPorts P (W ⊕ SeededWorkspace P)) Bool :=
  readChallenge (fun ch => (((seededKernel keyS enc out digest k ch).host W).link Y))

/-- The corrupt-sender key test with a seeded packet hash of `k` field elements. The
seed is the classical state of the packet backend, drawn at its initialization inside
the program. As in `test`, the only advice belongs to the environment. -/
def seededTest [Nonempty P.RowPub] {Q R : Type} {L : ℕ → Q → Type} (keyS : ProbComp P.KeyCoins)
    (enc : P.Packet ↪ F) (out : F →+ G) (digest : G ≃ BitVec P.wb) (k : ℕ)
    (A : SenderSim.RealAdv P Q R L) (Z : Env P Q R L) :
    QEnvironmentOn (Sender.KeyGame P keyS).L (Sender.KeyGame P keyS).spec where
  Reg κ := (Z.Reg κ ⊕ A.Reg κ) ⊕ SeededWorkspace P
  wires _ := inferInstance
  init κ z := zeroExtend (zeroExtend (Z.init κ z) (Wires.card (A.Reg κ))) (Wires.card (SeededWorkspace P))
  prog κ z := seededProgram keyS enc out digest k (caller A Z κ z)

variable [Fintype G] [DecidableEq G]

/-- **The seeded program has the law of the original program** against the key world of
every challenge law, for a caller with at most `q` packet calls and a seed of exactly
`2 (q + 2)` field elements. -/
theorem seededProgram_run {W Ref : Type} [Wires W] [Fintype Ref] [DecidableEq Ref]
    (keyS : ProbComp P.KeyCoins) (κ : ℕ) (law : ProbComp (Lattice.Challenge P))
    (enc : P.Packet ↪ F) (out : F →+ G) (onto : Function.Surjective out)
    (digest : G ≃ BitVec P.wb) {q : ℕ}
    (Y : ProbOracleComp (QPorts W (CutLend P) (CutReply P)) Bool)
    (hY : IsCostBounded (portCost bindCost) Y q) (ψ : DeviceState (Wires.card W) Ref Unit) :
    (Sender.keyWorld P law κ).run (seededProgram keyS enc out digest (2 * (q + 2)) Y)
        (zeroExtend ψ (Wires.card (SeededWorkspace P))) =
      (Sender.keyWorld P law κ).run (keyProgramC keyS Y) (zeroExtend ψ (Wires.card (Workspace P))) := by
  rw [← packetTrial_uniform keyS κ law Y ψ,
    ← packetTrial_seeded keyS law
      (packetPolynomial_independent enc out onto digest (2 * (q + 2))) Y hY ψ]
  unfold seededProgram packetTrial
  rw [readChallenge_run]
  apply congrArg (PMF.bind _)
  funext ch
  exact (QMachine.run_comp (sampleMachine keyS ch) (seededBackend enc out digest (2 * (q + 2))) Y ψ).trans
    (Compact.Parallel.congr (Compact.Parallel.congr (Compact.main_runEq P)
      (seededPacket_run _ _)) (Oracles.two_run P) _ _)

variable [Nonempty P.RowPub] {Q R : Type} {L : ℕ → Q → Type}

/-- **The seeded test has the law of the original test** against the key world of every
challenge law, when the linked adversary and environment make at most `q` external
packet-hash calls and the seed has exactly `2 (q + 2)` field elements. -/
theorem seededTest_run (keyS : ProbComp P.KeyCoins) (A : SenderSim.RealAdv P Q R L)
    (Z : Env P Q R L) (κ : ℕ) (z : List Bool) (law : ProbComp (Lattice.Challenge P))
    (enc : P.Packet ↪ F) (out : F →+ G) (onto : Function.Surjective out)
    (digest : G ≃ BitVec P.wb) {q : ℕ}
    (h : IsCostBounded (portCost routedBindCost)
      ((((A κ {0}).liftRight (LP P) (partySpec 2 (BatchInput P) (OTOutput P.Output))).host
        (Z.Reg κ)).link (Z κ z)) q) :
    let Ds := seededTest keyS enc out digest (2 * (q + 2)) A Z
    let D := test keyS A Z
    (Sender.keyWorld P law κ).run (Ds κ z) (Ds.init κ z) =
      (Sender.keyWorld P law κ).run (D κ z) (D.init κ z) :=
  seededProgram_run (W := Z.Reg κ ⊕ A.Reg κ) keyS κ law enc out onto digest (caller A Z κ z)
    (senderCost _ h) (zeroExtend (Z.init κ z) (Wires.card (A.Reg κ)))

end QromOT.BatchOT.FS.KeyMemory

namespace QromOT.BatchOT.FS.KeyMemory
open QromOT.BatchOTq Cslib Cslib.Quantum CorruptSender
open Cslib.Crypto Cslib.Crypto.Protocols.UC Cslib.Crypto.Protocols.UC.Quantum
open OracleComp (IsCostBounded)
open QromOT.BatchOTq.Final.Batch169

variable {F G : Type} [Field F] [Fintype F] [DecidableEq F] [AddGroup G] [Fintype G] [DecidableEq G]
  {Q R : Type} {L : ℕ → Q → Type}

section
local instance : Nonempty reference.Seed := inferInstanceAs (Nonempty Instance.batch169.Seed)
local instance : Nonempty reference.OutSeed := inferInstanceAs (Nonempty Instance.batch169.OutSeed)
local instance : Nonempty reference.RowPub := inferInstanceAs (Nonempty Instance.batch169.RowPub)

/-- **Adaptive packet replacement, reference profile.** The switched module-LWE
distinguisher built from the seeded test, with a seed of exactly `2 (q + 2)` field
elements, has the advantage of the switched distinguisher of the original test,
whenever the linked adversary and environment make at most `q` external packet-hash
calls. -/
theorem seeded_mlwe_run_reference (enc : reference.Packet ↪ F) (out : F →+ G)
    (onto : Function.Surjective out) (digest : G ≃ BitVec reference.wb)
    (A : SenderSim.RealAdv reference Q R L) (Z : Env reference Q R L) (κ : ℕ) (z : List Bool)
    {q : ℕ} (h : IsCostBounded (portCost routedBindCost)
      ((((A κ {0}).liftRight (LP reference)
        (partySpec 2 (BatchInput reference) (OTOutput reference.Output))).host
        (Z.Reg κ)).link (Z κ z)) q) (law : ProbComp KeySwitch.Challenge845) :
    let Ds := Final.switchDist (seededTest (P := reference) keyS169 enc out digest (2 * (q + 2)) A Z)
    let D := Final.switchDist (test (P := reference) keyS169 A Z)
    (Final.mlweWorld law κ).run (Ds κ z) (Ds.init κ z) =
      (Final.mlweWorld law κ).run (D κ z) (D.init κ z) := by
  intro Ds D
  let Kd := seededTest (P := reference) keyS169 enc out digest (2 * (q + 2)) A Z
  let Ko := test (P := reference) keyS169 A Z
  refine (Final.mlweWorld_run_liftReply law κ (Kd κ z) (Kd.init κ z)).trans ?_
  refine Eq.trans ?_ (Final.mlweWorld_run_liftReply law κ (Ko κ z) (Ko.init κ z)).symm
  apply congrArg (PMF.bind _)
  funext ch
  exact seededTest_run (P := reference) keyS169 A Z κ z (pure (Final.swK ch)) enc out onto digest h

/-- **Adaptive packet replacement, reference profile.** The switched module-LWE
distinguisher built from the seeded test, with a seed of exactly `2 (q + 2)` field
elements, has the advantage of the switched distinguisher of the original test,
whenever the linked adversary and environment make at most `q` external packet-hash
calls. Both worlds use `seeded_mlwe_run_reference`. -/
theorem seeded_packet_adv_reference (enc : reference.Packet ↪ F) (out : F →+ G)
    (onto : Function.Surjective out) (digest : G ≃ BitVec reference.wb)
    (A : SenderSim.RealAdv reference Q R L) (Z : Env reference Q R L) (κ : ℕ) (z : List Bool)
    {q : ℕ} (h : IsCostBounded (portCost routedBindCost)
      ((((A κ {0}).liftRight (LP reference)
        (partySpec 2 (BatchInput reference) (OTOutput reference.Output))).host
        (Z.Reg κ)).link (Z κ z)) q) :
    let Ds := Final.switchDist (seededTest (P := reference) keyS169 enc out digest (2 * (q + 2)) A Z)
    Final.MLWEGame.adv Ds κ z =
      Final.MLWEGame.adv (Final.switchDist (test (P := reference) keyS169 A Z)) κ z := by
  intro Ds
  unfold QGame.adv
  exact congrArg₂ Game.advantage (seeded_mlwe_run_reference enc out onto digest A Z κ z h _)
    (seeded_mlwe_run_reference enc out onto digest A Z κ z h _)
end

section
local instance : Nonempty compact.Seed := inferInstanceAs (Nonempty Soft169.profile.Seed)
local instance : Nonempty compact.OutSeed := inferInstanceAs (Nonempty Soft169.profile.OutSeed)
local instance : Nonempty compact.RowPub := inferInstanceAs (Nonempty Soft169.profile.RowPub)

/-- The output laws of the compact profile's switched distinguishers agree under every
challenge law, as `seeded_mlwe_run_reference`. -/
theorem seeded_mlwe_run_compact (enc : compact.Packet ↪ F) (out : F →+ G)
    (onto : Function.Surjective out) (digest : G ≃ BitVec compact.wb)
    (A : SenderSim.RealAdv compact Q R L) (Z : Env compact Q R L) (κ : ℕ) (z : List Bool)
    {q : ℕ} (h : IsCostBounded (portCost routedBindCost)
      ((((A κ {0}).liftRight (LP compact)
        (partySpec 2 (BatchInput compact) (OTOutput compact.Output))).host
        (Z.Reg κ)).link (Z κ z)) q) (law : ProbComp Soft169.Switch.Challenge845) :
    let Ds := Soft169.Game.switchDist
      (seededTest (P := compact) Soft169.keyS enc out digest (2 * (q + 2)) A Z)
    let D := Soft169.Game.switchDist (test (P := compact) Soft169.keyS A Z)
    (Soft169.Game.mlweWorld law κ).run (Ds κ z) (Ds.init κ z) =
      (Soft169.Game.mlweWorld law κ).run (D κ z) (D.init κ z) := by
  intro Ds D
  let Kd := seededTest (P := compact) Soft169.keyS enc out digest (2 * (q + 2)) A Z
  let Ko := test (P := compact) Soft169.keyS A Z
  refine (Soft169.Game.mlweWorld_run_liftReply law κ (Kd κ z) (Kd.init κ z)).trans ?_
  refine Eq.trans ?_ (Soft169.Game.mlweWorld_run_liftReply law κ (Ko κ z) (Ko.init κ z)).symm
  apply congrArg (PMF.bind _)
  funext ch
  exact seededTest_run (P := compact) Soft169.keyS A Z κ z (pure (Soft169.Game.swK ch))
    enc out onto digest h

/-- **Adaptive packet replacement, compact profile**, as `seeded_packet_adv_reference`. -/
theorem seeded_packet_adv_compact (enc : compact.Packet ↪ F) (out : F →+ G)
    (onto : Function.Surjective out) (digest : G ≃ BitVec compact.wb)
    (A : SenderSim.RealAdv compact Q R L) (Z : Env compact Q R L) (κ : ℕ) (z : List Bool)
    {q : ℕ} (h : IsCostBounded (portCost routedBindCost)
      ((((A κ {0}).liftRight (LP compact)
        (partySpec 2 (BatchInput compact) (OTOutput compact.Output))).host
        (Z.Reg κ)).link (Z κ z)) q) :
    let Ds := Soft169.Game.switchDist
      (seededTest (P := compact) Soft169.keyS enc out digest (2 * (q + 2)) A Z)
    Soft169.Game.MLWEGame.adv Ds κ z =
      Soft169.Game.MLWEGame.adv (Soft169.Game.switchDist (test (P := compact) Soft169.keyS A Z)) κ z := by
  intro Ds
  unfold QGame.adv
  exact congrArg₂ Game.advantage (seeded_mlwe_run_compact enc out onto digest A Z κ z h _)
    (seeded_mlwe_run_compact enc out onto digest A Z κ z h _)
end

/-! ### The hypotheses on the hash are satisfiable

For every parameter set: `F = GF(2^n)` with `n = |Packet| + wb + 1`, an injective
encoding of the packets, `G = (ZMod 2)^wb` with `out` the first `wb` coordinates in an
`F_2`-basis of `F` (additive and onto), and a bijection of `G` with `BitVec wb`. M4
supplies the efficient instance (raw rank bits, `n = bits Packet`). -/
theorem packetHash_satisfiable (P : Params) :
    ∃ n : ℕ, ∃ (_ : Fintype (GaloisField 2 n)) (_ : P.Packet ↪ GaloisField 2 n)
      (out : GaloisField 2 n →+ (Fin P.wb → ZMod 2)),
      Function.Surjective out ∧ Nonempty ((Fin P.wb → ZMod 2) ≃ BitVec P.wb) := by
  classical
  let n := Fintype.card P.Packet + P.wb + 1
  have hn : n ≠ 0 := Nat.succ_ne_zero _
  let : Fintype (GaloisField 2 n) := Fintype.ofFinite _
  have hcard : Fintype.card (GaloisField 2 n) = 2 ^ n := by
    rw [← Nat.card_eq_fintype_card, GaloisField.card 2 n hn]
  have hle : Fintype.card P.Packet ≤ Fintype.card (GaloisField 2 n) := by
    rw [hcard]
    exact (Fintype.card P.Packet).lt_two_pow_self.le.trans
      (Nat.pow_le_pow_right (by norm_num) (by omega))
  obtain ⟨enc⟩ := Function.Embedding.nonempty_of_card_le hle
  have hw : P.wb ≤ n := by omega
  let b := Module.finBasisOfFinrankEq (ZMod 2) (GaloisField 2 n) (GaloisField.finrank 2 hn)
  let out := ((LinearMap.funLeft (ZMod 2) (ZMod 2) (Fin.castLE hw)).comp
    b.equivFun.toLinearMap).toAddMonoidHom
  have onto : Function.Surjective out :=
    (Fin.castLE_injective hw).surjective_comp_right.comp b.equivFun.surjective
  have hbit : Fintype.card (ZMod 2) = Fintype.card Bool := by simp
  exact ⟨n, inferInstance, enc, out, onto,
    ⟨(Equiv.arrowCongr (Equiv.refl _) (Fintype.equivOfCardEq hbit)).trans (bitVecEquiv P.wb).symm⟩⟩

end QromOT.BatchOT.FS.KeyMemory
