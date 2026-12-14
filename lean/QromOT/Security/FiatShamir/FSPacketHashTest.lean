import QromOT.Security.FiatShamir.Key.Test
import QromOT.Security.FiatShamir.PacketHashExperiment
import CslibFrontier.Crypto.Protocols.UC.Quantum.Potential

/-! # Packet-hash queries inside the corrupt-sender key test

Count at the four-oracle interface of the controller, before its composition
with the backend. Both classical packet reads and coherent packet queries
cost one. The other three domains and private computations cost zero here.
-/
noncomputable section
namespace QromOT.BatchOT.FS.KeyMemory
open QromOT.BatchOTq Cslib Cslib.Quantum Cslib.Quantum.CompressedOracle CorruptSender
open Cslib.Crypto.Protocols.UC Cslib.Crypto.Protocols.UC.Quantum RoutedOracle
open OracleComp (IsCostBounded IsCostBoundedPot)
variable {P : Params}

/-- The second of the four imported oracle domains is the packet hash. -/
def packetCost : ((Port P.Addr ⊕ Port P.Packet) ⊕ (Port P.Flight1 ⊕ Port (Digests P))) → ℕ
  | .inl (.inr _) => 1
  | _ => 0

private abbrev cost (P : Params) (V : Type) := portCost (WZ := V) (LE := FourL P) (packetCost (P := P))

/-- The two physical reads are made during a single response check. -/
def remaining (s : Memory P) : ℕ := match s.phase with
  | .start | .checking _ => 2
  | .waiting _ | .done _ => 0

private theorem list_free {V : Type} (w : Write P) (l : List P.Addr) (T : P.Table) :
    IsCostBounded (cost P V) (ProbOracleComp.simulate (core w) (readList l T)) 0 := by
  induction l generalizing T with
  | nil => exact .pure _ _
  | cons x xs ih =>
    simp only [readList, ProbOracleComp.simulate_bind, readMain, ProbOracleComp.simulate_query, core]
    cases e : w x <;> simp only [pure_bind]
    · exact (IsCostBounded.query _).bind (m := 0) fun _ => ih _
    · exact ih _

private theorem eval_free {V β : Type} (w : Write P) (T : P.Table) (u : Finset P.Addr)
    (v : P.Table → Finset P.Addr) (f : P.Table → β) :
    IsCostBounded (cost P V) (ProbOracleComp.simulate (core w) (readEval T u v f)) 0 := by
  simp only [readEval,readSet,ProbOracleComp.simulate_bind,ProbOracleComp.simulate_pure]
  exact (list_free w _ _).bind (m := 0) fun _ =>
    (list_free w _ _).bind (m := 0) fun _ => .pure _ _

/-- A zero-packet-cost prefix can precede a continuation with terminal potential. -/
private theorem free_then {ι α β : Type} {spec : ι → Type} {c : ι → ℕ}
    {p : OracleComp spec α} {f : α → OracleComp spec β} {Φ : β → ℕ} {n : ℕ}
    (hp : IsCostBounded c p 0) (hf : ∀ a, IsCostBoundedPot c Φ (f a) n) :
    IsCostBoundedPot c Φ (p >>= f) n :=
  by
    simpa using (IsCostBoundedPot.of_isCostBounded (Φ := fun _ => 0) (m := 0) hp (fun _ => le_rfl)).bind
      (m := n) (fun a => by simpa using hf a)

private theorem tick_packet {V : Type} [Nonempty P.Table] (w : Write P) (b : Bool) (s : Memory P) :
    IsCostBoundedPot (cost P V) (fun x => remaining x.2) (tickQ w b s) (remaining s) := by
  obtain ⟨r,k,c,ph,fromR,fromS⟩ := s
  cases ph with
  | done => exact .pure _ _ le_rfl
  | start =>
    cases b with
    | false => exact .pure _ _ le_rfl
    | true => exact .query_bind fun _ => .pure _ _ le_rfl
  | checking d =>
    cases fromS with
    | none => exact .pure _ _ le_rfl
    | some m =>
      cases m <;> try exact .pure _ _ le_rfl
      cases c with
      | none => exact .pure _ _ le_rfl
      | some σ =>
        simp only [tickQ,tick,Option.isNone_some,Bool.false_eq_true,ite_false,atResponse,
          receiverOnQ,ProbOracleComp.simulate_bind,readBind,ProbOracleComp.simulate_query,core,
          bind_assoc]
        apply IsCostBoundedPot.query_bind (n := 1)
        intro h
        apply IsCostBoundedPot.query_bind (n := 1)
        intro ρ
        apply IsCostBoundedPot.query_bind (n := 0)
        intro h'
        apply free_then (eval_free _ _ _ _ _)
        intro lab
        cases lab <;> exact .pure _ _ le_rfl
  | waiting lab =>
    cases fromS with
    | none => exact .pure _ _ le_rfl
    | some m =>
      cases m <;> try exact .pure _ _ le_rfl
      cases c with
      | none => exact .pure _ _ le_rfl
      | some σ =>
        simp only [tickQ,tick,atPayload,receiverOnQ,ProbOracleComp.simulate_bind,bind_assoc]
        apply free_then (eval_free _ _ _ _ _)
        intro out
        cases out <;> exact .pure _ _ le_rfl

theorem net_packet [Nonempty P.Table] (w : Write P) (q : Query P) (s : Memory P) :
    IsCostBoundedPot (cost P (Empty ⊕ lend P q)) (fun x => remaining x.2)
      (net w q s) (bindCost (.inr q) + remaining s) := by
  cases q with
  | read => exact .pure _ _ (by simp [bindCost])
  | deliver i =>
    rcases fin_two_cases i with rfl | rfl
    · exact .pure _ _ (by simp [bindCost])
    · simp only [bindCost,zero_add,net,show (1 : Fin 2) ≠ 0 by decide,ite_false]
      exact tick_packet w true s
  | inject i m =>
    rcases fin_two_cases i with rfl | rfl
    · simp only [bindCost,zero_add,net,ite_true]
      exact tick_packet w false {s with fromSender := some m}
    · exact .pure _ _ (by simp [bindCost])
  | main =>
    simp only [net, core, bind_assoc, bindCost, zero_add]
    exact .query_bind fun _ => .query_bind fun _ => .pure _ _ le_rfl
  | bind =>
    rw [show bindCost (P := P) (.inr .bind) + remaining s = remaining s + 1 by simp [bindCost,Nat.add_comm]]
    exact
      (IsCostBoundedPot.query_bind (cost := cost P (Empty ⊕ lend P .bind))
        (n := remaining s) (Φ := fun x : Option (Message P) × Memory P => remaining x.2)
        (cont := fun _ => pure (none,s)) (fun _ => .pure _ _ le_rfl) :
        IsCostBoundedPot _ _ (net w .bind s) (remaining s + 1))
  | first | challenge =>
    simp only [bindCost,zero_add]
    exact .query_bind fun _ => .pure _ _ le_rfl

theorem party_remaining (i : Fin 2) (x : BatchInput P) (s : Memory P) :
    remaining (partyCall i x s).2 = remaining s := by
  by_cases h : i = 0
  · simp [partyCall,h]
  · cases x with
    | send => simp [partyCall,h]
    | choose => cases hc : s.choice <;> simp [partyCall,h,hc,remaining]
    | query => cases hp : s.phase <;> simp [partyCall,h,hp]

variable [Nonempty P.Table] [Nonempty P.Seed] [Nonempty P.OutSeed]

/-- The program at the exact cut in `kernel` between its receiver controller and
the four backends. All replies, wire operations and subsequent calls of Y may
be adaptive. The bound is per execution, for each external MLWE challenge. -/
theorem linked_packet_queries {W α : Type} (keyS : ProbComp P.KeyCoins) (ch : Lattice.Challenge P)
    (Y : ProbOracleComp (QPorts W (CutLend P) (CutReply P)) α) {q : ℕ}
    (hY : IsCostBounded (portCost bindCost) Y q) :
    IsCostBounded (cost P (W ⊕ Empty)) (((sampleMachine keyS ch).host W).link Y) (q + 2) := by
  apply QMachine.isCostBounded_host_link_of_pot (sampleMachine keyS ch) W
    (fun s => remaining s.2) 2 _ _ hY
  · intro s
    cases h : s.2.phase <;> simp [remaining,h]
  · rintro p ⟨d,s⟩
    apply IsCostBoundedPot.map
    rcases p with ⟨i,x⟩ | nq
    · apply IsCostBoundedPot.pure
      simp only [bindCost,zero_add,party_remaining]
      exact le_rfl
    · exact net_packet (d.write ch) nq s

/-- Specialize the query ledger to the corrupt-sender test with the actual
linked adversary and environment and their public routing. -/
theorem test_packet_queries {Q R : Type} {L : ℕ → Q → Type}
    [Nonempty P.RowPub] (keyS : ProbComp P.KeyCoins) (A : SenderSim.RealAdv P Q R L)
    (Z : Env P Q R L) (κ : ℕ) (z : List Bool) (ch : Lattice.Challenge P) {q : ℕ}
    (h : IsCostBounded (portCost routedBindCost)
      ((((A κ {0}).liftRight (LP P) (partySpec 2 (BatchInput P) (OTOutput P.Output))).host
        (Z.Reg κ)).link (Z κ z)) q) :
    IsCostBounded (cost P _) (((sampleMachine keyS ch).host _).link (caller A Z κ z)) (q + 2) :=
  linked_packet_queries keyS ch _ (senderCost _ h)

/-- Expose the packet-counted program inside the existing distinguisher. This
is an equality of acceptance probabilities for *each* challenge law, so it
applies separately on both sides of the MLWE distinguishing advantage. -/
theorem keyProgramC_packet_run {W Ref : Type} [Wires W] [Fintype Ref] [DecidableEq Ref]
    (keyS : ProbComp P.KeyCoins) (κ : ℕ) (law : ProbComp (Lattice.Challenge P))
    (Y : ProbOracleComp (QPorts W (CutLend P) (CutReply P)) Bool)
    (ψ : DeviceState (Wires.card W) Ref Unit) :
    ((Sender.keyWorld P law κ).run (keyProgramC keyS Y) (zeroExtend ψ (Wires.card (Workspace P)))) =
      law.eval.bind fun ch => (Oracles.tables P).run (((sampleMachine keyS ch).host W).link Y)
        (zeroExtend ψ (Wires.card Empty)) := by
  unfold keyProgramC
  rw [readChallenge_run]
  apply congrArg (PMF.bind _)
  funext ch
  exact (QMachine.run_comp (sampleMachine keyS ch) (Oracles.compressed P) Y ψ).trans
    (Oracles.four_run P _ _)

/-- A price for the hash component only. The same per-call price is safe
for classical reads and coherent queries. The codec includes encoding,
validity and route-mask costs in both directions. -/
def packetWork (q tSetup tCodec tStep tCopy : ℕ) : ℕ :=
  tSetup + (q+2) * (tCodec + 4*(q+2)*tStep + tCopy)

theorem packetWork_bound {F B : Type} [Field F] (out : F → B) (update : B → B ≃ B)
    (x : F) (c : ℕ → F) (q calls tSetup tCodec tStep tCopy : ℕ) (hc : calls ≤ q + 2) :
    tSetup + calls * (tCodec +
      (PacketHash.Work.cleanQuery out update x c (2*(q+2)) tStep tCopy).work)
      ≤ packetWork q tSetup tCodec tStep tCopy := by
  unfold packetWork
  apply Nat.add_le_add_left
  apply Nat.mul_le_mul hc
  simp only [PacketHash.Work.cleanQuery, PacketHash.Work.Program.seq, PacketHash.Work.Program.undo,
    PacketHash.Work.liftScratch, PacketHash.Work.copyDigest, PacketHash.Work.forward_cost]
  apply le_of_eq
  ring

/-- The polynomial budgets already required by the reduction imply a packet
budget even when the user supplies no separate routed-query certificate. -/
theorem test_packet_queries_poly {Q R : Type} {L : ℕ → Q → Type}
    [Nonempty P.RowPub] (keyS : ProbComp P.KeyCoins) (A : SenderSim.RealAdv P Q R L)
    (Z : Env P Q R L) {pA pZ : Polynomial ℕ} (hA : A.PolyBounded pA) (hZ : Z.PolyBounded pZ)
    (κ : ℕ) (z : List Bool) (ch : Lattice.Challenge P) :
    IsCostBounded (cost P _) (((sampleMachine keyS ch).host _).link (caller A Z κ z))
      ((countPoly pA pZ).eval κ + 2) := by
  apply test_packet_queries
  rw [countPoly_eval]
  apply (QMachine.isQueryBounded_host_link (QMachine.isBounded_liftRight _ _ (hA κ {0}))
    (hZ κ z)).of_le
  rintro (n | op | ⟨(p | p | q),e⟩)
  · exact Nat.zero_le _
  · exact Nat.zero_le _
  · exact Nat.zero_le _
  · exact Nat.zero_le _
  · cases q <;> first | exact le_rfl | exact Nat.zero_le _

private theorem scaleCost {ι α : Type} {spec : ι → Type} {cost : ι → ℕ}
    {program : OracleComp spec α} {n : ℕ} (h : IsCostBounded cost program n) (t : ℕ) :
    IsCostBounded (fun op => cost op * t) program (n * t) := by
  induction h with
  | pure => exact .pure _ _
  | liftBind q cont n _ ih =>
    simpa only [Nat.add_mul] using
      (IsCostBounded.liftBind (cost := fun op => cost op * t) q cont (n*t) ih)

/-- Charge the hash component of the very same linked program in work units.
This excludes seed setup (charged once) and nonpacket work (charged separately). -/
theorem test_packet_work {Q R : Type} {L : ℕ → Q → Type}
    [Nonempty P.RowPub] (keyS : ProbComp P.KeyCoins) (A : SenderSim.RealAdv P Q R L)
    (Z : Env P Q R L) (κ : ℕ) (z : List Bool) (ch : Lattice.Challenge P) {q : ℕ}
    (h : IsCostBounded (portCost routedBindCost)
      ((((A κ {0}).liftRight (LP P) (partySpec 2 (BatchInput P) (OTOutput P.Output))).host
        (Z.Reg κ)).link (Z κ z)) q) (tCodec tStep tCopy : ℕ) :
    IsCostBounded (fun op => cost P _ op * (tCodec + 4*(q+2)*tStep + tCopy))
      (((sampleMachine keyS ch).host _).link (caller A Z κ z)) (packetWork q 0 tCodec tStep tCopy) := by
  simpa only [packetWork,zero_add] using
    scaleCost (test_packet_queries keyS A Z κ z ch h) (tCodec + 4*(q+2)*tStep + tCopy)

/-- Substitute any sampled packet table at exactly one of the four ports.
The other three domains keep their original independent laws. -/
def tablesWithPacket (draw : ProbComp P.BindTable) :=
  Compact.Parallel.pair (Compact.Parallel.pair (Compact.tableMain P)
    { Compact.tableBind P with init := draw }) (Oracles.twoTables P)

/-- The existing MLWE key test expressed at the replacement site. The uniform
instance has precisely the law of the original program. -/
def packetTrial {W Ref : Type} [Wires W] [Fintype Ref] [DecidableEq Ref]
    (keyS : ProbComp P.KeyCoins) (law : ProbComp (Lattice.Challenge P))
    (draw : ProbComp P.BindTable)
    (Y : ProbOracleComp (QPorts W (CutLend P) (CutReply P)) Bool)
    (ψ : DeviceState (Wires.card W) Ref Unit) : PMF Bool :=
  law.eval.bind fun ch => (tablesWithPacket draw).run (((sampleMachine keyS ch).host W).link Y)
    (zeroExtend ψ (Wires.card Empty))

theorem packetTrial_uniform {W Ref : Type} [Wires W] [Fintype Ref] [DecidableEq Ref]
    (keyS : ProbComp P.KeyCoins) (κ : ℕ) (law : ProbComp (Lattice.Challenge P))
    (Y : ProbOracleComp (QPorts W (CutLend P) (CutReply P)) Bool)
    (ψ : DeviceState (Wires.card W) Ref Unit) :
    packetTrial keyS law (ProbComp.uniform _) Y ψ =
      (Sender.keyWorld P law κ).run (keyProgramC keyS Y) (zeroExtend ψ (Wires.card (Workspace P))) :=
  (keyProgramC_packet_run keyS κ law Y ψ).symm

/-- The packet backend stores one shared seed. The table argument to
`typedTableAnswer` is a function of that seed, used also on classical reads. -/
def seededPacket {D : Type} (sample : ProbComp D) (H : D → P.BindTable) : Compact.BindOracle P Empty where
  State := D
  init := sample
  handle
    | .read x => fun d => pure (H d x,d)
    | .query S => fun d => PFunctor.FreeM.liftBind (Sum.inr (Sum.inl ⟨_, Function.Embedding.inr,
        .unitary (xorGate (typedTableAnswer (Compact.bindEnc P) (routedAddr (decode P.Packet) S) (H d)))⟩))
      fun _ => pure ((),d)

omit [Nonempty P.Table] [Nonempty P.Seed] [Nonempty P.OutSeed] in
theorem seededPacket_run {D : Type} (sample : ProbComp D) (H : D → P.BindTable) :
    Compact.RunEq (seededPacket sample H) { Compact.tableBind P with init := H <$> sample } := by
  intro W Ref α _ _ _ Y ψ
  apply QMachine.run_eq_of_map _ _ H _ _ Y ψ
  · exact ProbComp.eval_map _ _
  · intro q d
    cases q <;> rfl

/-- The polynomial family used by the fixed-query density-matrix result. -/
def packetPolynomial {F G : Type} [Field F] [AddGroup G] (enc : P.Packet ↪ F)
    (out : F →+ G) (digest : G ≃ BitVec P.wb) {k : ℕ} (c : Fin k → F) : P.BindTable :=
  fun x => digest (out (Cslib.Probability.polynomialHash c (enc x)))

omit [Nonempty P.Table] [Nonempty P.Seed] [Nonempty P.OutSeed] in
/-- On a valid packet the clean reversible query writes its polynomial digest
and restores scratch to zero. Coefficients outside the seed are never read. -/
theorem packetPolynomial_action {F G : Type} [Field F] [AddGroup G] (enc : P.Packet ↪ F)
    (out : F →+ G) (digest : G ≃ BitVec P.wb) (update : BitVec P.wb → BitVec P.wb ≃ BitVec P.wb)
    (k : ℕ) (c : Fin k → F) (x : P.Packet) (b : BitVec P.wb) (tStep tCopy : ℕ) :
    (PacketHash.Work.cleanQuery (fun a => digest (out a)) update (enc x)
      (fun i => if hi : i < k then c (Fin.rev ⟨i,hi⟩) else 0) k tStep tCopy).action (0,b) =
      (0,update (packetPolynomial enc out digest c x) b) := by
  rw [PacketHash.Work.cleanQuery_action]
  have hc : (fun i : Fin k => if hi : (Fin.rev i).val < k then c (Fin.rev ⟨(Fin.rev i).val,hi⟩) else 0) = c := by
    funext i
    rw [dite_eq_left (Fin.rev i).isLt]
    exact congrArg c (Fin.rev_rev i)
  rw [hc]
  rfl

omit [Nonempty P.Table] [Nonempty P.Seed] [Nonempty P.OutSeed] in
open Cslib.Probability in
theorem packetPolynomial_independent {F G : Type} [Field F] [Fintype F] [DecidableEq F]
    [AddGroup G] [Fintype G] [DecidableEq G] (enc : P.Packet ↪ F)
    (out : F →+ G) (onto : Function.Surjective out) (digest : G ≃ BitVec P.wb) (k : ℕ) :
    IsKWiseIndependentHash k (packetPolynomial enc out digest (k := k)) :=
  (((isKWiseIndependentHash_polynomialHash (F := F) k).comp enc.injective
    ).comp_surjective_addMonoidHom out onto).map_equiv digest

/-- Plug the seeded backend into the actual challenge experiment. Its entire
output law equals the packet-table experiment under the *induced* table
distribution, for arbitrary adaptive callers and either MLWE law. -/
theorem seeded_packet_trial {W Ref D : Type} [Wires W] [Fintype Ref] [DecidableEq Ref]
    (sample : ProbComp D) (H : D → P.BindTable) (keyS : ProbComp P.KeyCoins)
    (law : ProbComp (Lattice.Challenge P))
    (Y : ProbOracleComp (QPorts W (CutLend P) (CutReply P)) Bool)
    (ψ : DeviceState (Wires.card W) Ref Unit) :
    let backend := Compact.Parallel.pair (Compact.Parallel.pair (Compact.tableMain P)
      (seededPacket sample H)) (Oracles.twoTables P)
    (law.eval.bind fun ch => ((sampleMachine keyS ch).comp backend).run Y ψ) =
      packetTrial keyS law (H <$> sample) Y ψ := by
  intro backend
  apply congrArg (PMF.bind _)
  funext ch
  rw [QMachine.run_comp]
  exact Compact.Parallel.congr (Compact.Parallel.congr (fun _ _ => rfl) (seededPacket_run sample H))
    (fun _ _ => rfl) _ _

theorem test_packet_uniform {Q R : Type} {L : ℕ → Q → Type} [Nonempty P.RowPub]
    (keyS : ProbComp P.KeyCoins) (A : SenderSim.RealAdv P Q R L) (Z : Env P Q R L)
    (κ : ℕ) (z : List Bool) (law : ProbComp (Lattice.Challenge P)) :
    let D := test keyS A Z
    (Sender.keyWorld P law κ).run (D κ z) (D.init κ z) =
      packetTrial keyS law (ProbComp.uniform _) (caller A Z κ z)
        (zeroExtend (Z.init κ z) (Wires.card (A.Reg κ))) :=
  (packetTrial_uniform (P := P) (W := Z.Reg κ ⊕ A.Reg κ) keyS κ law (caller A Z κ z)
    (zeroExtend (Z.init κ z) (Wires.card (A.Reg κ)))).symm

open QromOT.BatchOTq.Final.Batch169

section
local instance : Nonempty reference.Seed := inferInstanceAs (Nonempty Instance.batch169.Seed)
local instance : Nonempty reference.OutSeed := inferInstanceAs (Nonempty Instance.batch169.OutSeed)
local instance : Nonempty reference.RowPub := inferInstanceAs (Nonempty Instance.batch169.RowPub)

/-- Expose the packet-hash cut in the reference profile's switched MLWE test,
including the switch's fallback challenge if a pivot is singular. -/
theorem reference_mlwe_packet_run {Q R : Type} {L : ℕ → Q → Type}
    (A : SenderSim.RealAdv reference Q R L) (Z : Env reference Q R L)
    (κ : ℕ) (z : List Bool) (law : ProbComp KeySwitch.Challenge845) :
    let D := Final.switchDist (test (P := reference) keyS169 A Z)
    (Final.mlweWorld law κ).run (D κ z) (D.init κ z) =
      law.eval.bind fun ch => packetTrial (P := reference) (W := Z.Reg κ ⊕ A.Reg κ) keyS169 (pure (Final.swK ch)) (ProbComp.uniform _) (caller A Z κ z)
        (zeroExtend (Z.init κ z) (Wires.card (A.Reg κ))) := by
  intro D
  let K := test (P := reference) keyS169 A Z
  refine (Final.mlweWorld_run_liftReply law κ (K κ z) (K.init κ z)).trans ?_
  apply congrArg (PMF.bind _)
  funext ch
  change ((Sender.keyWorld reference (pure (Final.swK ch)) κ).run _ _) = _
  exact test_packet_uniform (P := reference) keyS169 A Z κ z (pure (Final.swK ch))
end

section
local instance : Nonempty compact.Seed := inferInstanceAs (Nonempty Soft169.profile.Seed)
local instance : Nonempty compact.OutSeed := inferInstanceAs (Nonempty Soft169.profile.OutSeed)
local instance : Nonempty compact.RowPub := inferInstanceAs (Nonempty Soft169.profile.RowPub)

/-- Expose the packet-hash cut in the compact profile's switched MLWE test,
including the switch's fallback challenge if a pivot is singular. -/
theorem compact_mlwe_packet_run {Q R : Type} {L : ℕ → Q → Type}
    (A : SenderSim.RealAdv compact Q R L) (Z : Env compact Q R L)
    (κ : ℕ) (z : List Bool) (law : ProbComp Soft169.Switch.Challenge845) :
    let D := Soft169.Game.switchDist (test (P := compact) Soft169.keyS A Z)
    (Soft169.Game.mlweWorld law κ).run (D κ z) (D.init κ z) =
      law.eval.bind fun ch => packetTrial (P := compact) (W := Z.Reg κ ⊕ A.Reg κ) Soft169.keyS (pure (Soft169.Game.swK ch)) (ProbComp.uniform _) (caller A Z κ z)
        (zeroExtend (Z.init κ z) (Wires.card (A.Reg κ))) := by
  intro D
  let K := test (P := compact) Soft169.keyS A Z
  refine (Soft169.Game.mlweWorld_run_liftReply law κ (K κ z) (K.init κ z)).trans ?_
  apply congrArg (PMF.bind _)
  funext ch
  change ((Sender.keyWorld compact (pure (Soft169.Game.swK ch)) κ).run _ _) = _
  exact test_packet_uniform (P := compact) Soft169.keyS A Z κ z (pure (Soft169.Game.swK ch))
end

end QromOT.BatchOT.FS.KeyMemory
