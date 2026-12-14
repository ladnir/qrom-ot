module

public import QromOT.Concrete.NativeFSProfiles
public import QromOT.Security.Receiver.FreshnessProof

/-! # Stopping the four-round machine at the first receiver check
The stopped execution exposes the protocol's party and network ports. Once the
receiver would use its binding table to check a response, the monitor records
the packet and freezes. Its observation is the first packet or none.
-/
@[expose] public noncomputable section
namespace QromOT.BatchOT.FS

open Finset
open scoped BigOperators Classical
open QromOT.BatchOTq Cslib Cslib.Quantum Cslib.Quantum.TableRegister Cslib.Quantum.PurifiedOracle
open Cslib.Crypto.Protocols.UC Cslib.Crypto.Protocols.UC.Quantum
open Cslib.Crypto.Protocols.UC.Quantum.FreshPair

variable {P : Params}

abbrev CutPort (P : Params) := (Fin 2 × BatchInput P) ⊕ Query P
abbrev CutLend (P : Params) := Sum.elim (LP P) (lend P)
abbrev CutReply (P : Params) := protocolSpec 2 (BatchInput P) (OTOutput P.Output)
  (Query P) (Option (Message P))
abbrev CutRest (P : Params) := State P ⊕ P.Flight4

def bindCost : CutPort P → ℕ
  | .inr .bind => 1
  | _ => 0

/-- At the first honest key delivery a hybrid can supply its own key message.
All subsequent deliveries and coherent hash queries use the regular handlers. -/
def keyDelivery (st : State P) (K : Option P.Flight1) (q : Query P) : Option (Step P) :=
  match K, q, st.receiver with
  | some keys, .deliver 1, .start =>
    let y := some (Message.keys keys)
    some (y,{st with fromReceiver := y, receiver := .checking (st.H.first keys)})
  | _, _, _ => none

/-- Record the first eligible response. Other activations use the original handlers.
The redundant binding-table field in the rest is fixed across every binding query. -/
def cutMachine (st₀ : State P) (K : Option P.Flight1) :
    QMachine Empty (fun _ : Empty => Empty) OracleSpec.empty (CutLend P) (CutReply P) where
  State := P.BindTable × CutRest P
  init := do
    let G ← ProbComp.uniform P.BindTable
    return (G, Sum.inl st₀)
  handle
    | .inl (i,x) => fun (G,r) => match r with
      | .inr L => pure (none, G, .inr L)
      | .inl st =>
        let (y,st') := party {0} i x st
        pure (y,G,.inl st')
    | .inr q => fun (G,r) => match r with
      | .inr L => pure (none, G, .inr L)
      | .inl st =>
        match checkAtCall st q with
        | some (_,f) => pure (none,G,.inr f)
        | none => match keyDelivery st K q with
          | some (y,z) => pure (y,G,.inl z)
          | none => (fun (y,st') => (y,G,Sum.inl {st' with bind := st.bind})) <$>
              network {0} q {st with bind := G}

/-- The actual binding gate is a single local query, including on invalid encodings. -/
theorem bindLocal (P : Params) :
    IsLocalKraus (fun (_ : Unit) (H : P.BindTable) =>
      (xorGate (bindFun P H) : Matrix (Fin (bits P.Packet + P.wb) → Bool) _ ℂ))
      (addrProj (b := P.wb) (decode P.Packet)) :=
  isLocalKraus_xorGate_decode (decode P.Packet) (fun _ v => bitVecEquiv P.wb v)
    (fun _ _ => false) (bindFun P) fun H x => by
      unfold bindFun
      cases decode P.Packet x <;> rfl

/-- The stopped machine uses one binding query on a live explicit binding port.
All other ports, including the call that selects the packet, cost zero. -/
theorem cutLocal (st₀ : State P) (K : Option P.Flight1) :
    (cutMachine st₀ K).HandlerTableLocal (Val := fun _ : P.Packet => BitVec P.wb)
      (CutRest P) (Equiv.refl _) (PMF.pure (.inl st₀)) bindCost where
  init := by
    simp [cutMachine, ProbComp.eval_uniform]
    rfl
  handle := by
    intro port r
    rcases port with ⟨i,x⟩ | q
    · cases r <;> exact .ret _ ⟨_, _, fun _ => rfl⟩
    · cases r with
      | inr L => exact .ret _ ⟨_, _, fun _ => rfl⟩
      | inl st =>
        have stable (b : P.BindTable → Option (Message P) × P.BindTable × CutRest P)
            (hb : ∀ G, b G = ((b st.bind).1,G,(b st.bind).2.2)) :
            ∃ y r', ∀ G, b G = (y,G,r') := ⟨_,_,hb⟩
        change GatesTableLocal _ _ _ (fun G => match checkAtCall st q with
          | some (_,f) => pure (none,G,Sum.inr f)
          | none => _)
        cases h : checkAtCall st q with
        | some val => exact .ret _ ⟨_, _, fun _ => rfl⟩
        | none =>
          change GatesTableLocal _ _ _ (fun G => match keyDelivery st K q with
            | some (y,z) => pure (y,G,Sum.inl z) | none => _)
          cases keyDelivery st K q with
          | some v => exact .ret _ ⟨v.1, Sum.inl v.2, fun _ => rfl⟩
          | none =>
            by_cases hb : q = .bind
            · subst q
              exact .query (q := 0) Function.Embedding.inr (fun G => xorGate (bindFun P G))
                (addrProj (b := P.wb) (decode P.Packet)) (bindLocal P) _
                (.ret _ ⟨none, Sum.inl st, fun _ => rfl⟩)
            · have eqn (G : P.BindTable) := networkBeforeCheck q st G h hb
              conv => arg 4; ext G; rw [eqn G]
              cases q with
              | deliver i | read i | inject i m =>
                simp only [network]
                split_ifs
                all_goals exact .ret _ (stable _ (fun _ => rfl))
              | bind => exact (hb rfl).elim
              | main | first | challenge =>
                exact .same Function.Embedding.inr _ _ (.ret _ (stable _ (fun _ => rfl)))

/-- The packet at the first check, or none if the caller never enables one. -/
def selected : CutRest P → Option P.Packet
  | .inl _ => none
  | .inr f => some f.1

/-- Run the native caller from the conditioned state and retain the first checked packet. -/
def cutProgram {W β : Type} (st : State P) (K : Option P.Flight1)
    (Z : ProbOracleComp (QPorts W (CutLend P) (CutReply P)) β) (G : P.BindTable) :
    ProbOracleComp (ClosedPorts (W ⊕ Empty)) (Option P.Packet) :=
  (fun x => selected x.2.2) <$> ((cutMachine st K).host W).runFrom Z (G,.inl st)

/-- The caller's native branch budget, counting explicit binding calls, suffices for
the first-packet search under arbitrary private quantum operations and scheduling. -/
theorem cutProgramLocal {W β Ref : Type} [Wires W] [Fintype Ref] [DecidableEq Ref] (st : State P) (K : Option P.Flight1)
    {Z : ProbOracleComp (QPorts W (CutLend P) (CutReply P)) β} {q : ℕ}
    (cost : OracleComp.IsCostBounded (portCost bindCost) Z q) :
    TableLocal (Val := fun _ : P.Packet => BitVec P.wb) Ref q (cutProgram st K Z) := by
  refine ((QMachine.gatesTableLocal_runFrom (cutLocal st K) cost (.inl st)).map
    (fun x => selected x.2.2) (P' := fun b => ∃ a, ∀ T, b T = a) ?_).toTableLocal Ref fun _ hb => hb
  rintro b ⟨y, r', hb⟩
  exact ⟨selected r', fun T => congrArg (fun x : β × (cutMachine st K).State => selected x.2.2) (hb T)⟩


/-- A checking receiver retains the digest of its own first message. -/
def DigestOK (st : State P) : Prop :=
  match st.receiver with
  | .checking d => d = st.H.first (Receiver.flight1 st.T st.r)
  | _ => True

theorem digestAtCheck (st : State P) (q : Query P) {d f}
    (ok : DigestOK st) (hit : checkAtCall st q = some (d,f)) :
    d = st.H.first (Receiver.flight1 st.T st.r) := by
  rcases st with ⟨T,Hb,H,r,s,choice,pairs,phase,sr,sent,fromS,fromR⟩
  cases q <;> try cases ‹Fin 2› using Fin.cases
  all_goals cases phase <;> cases choice <;> cases fromS <;> try cases ‹Message P›
  all_goals simp_all [checkAtCall, eligibleCheck, DigestOK]
  all_goals split at hit <;> simp_all

theorem digestAfterReceiver (st : State P) (start : Bool) (ok : DigestOK st) :
    DigestOK (receiverStep start st).2 := by
  rcases st with ⟨T,Hb,H,r,s,choice,pairs,phase,sr,sent,fromS,fromR⟩
  cases start <;> cases choice <;> cases phase <;> cases fromS <;> try cases ‹Message P›
  all_goals simp_all only [receiverStep, DigestOK, Bool.false_eq_true, ↓reduceIte, Option.bind_none, Option.bind_some]
  all_goals first | trivial | (cases he : check .. <;> simp_all)

theorem digestAfterParty (st : State P) (i : Fin 2) (x : BatchInput P) (ok : DigestOK st) :
    DigestOK (party {0} i x st).2 := by
  fin_cases i <;> cases x <;> simp [party]
  all_goals first | exact ok | split <;> exact ok

/-- Initialize the real receiver before its first activation. The monitor supplies
the independent binding table when the execution starts. -/
def initialRest (T : P.Table) (H : Hashes P) (r : RecvCoins P) (s : SendCoins P) : State P :=
  {T, H, r, s, bind := fun _ => 0}

/-- Event probability at the first check, averaged over the protocol's three tables.
The first-hash table and endpoint coins are conditioned on; they may depend on
the exposed tables. The native caller can make adaptive binding queries. -/
def FirstCheckBound (P : Params)
    (bad : P.Table → (Digests P → P.Seed) → P.Packet → P.Seed → Prop) (program : P.Table → P.Table := id) : Prop :=
  ∀ {W β Ref : Type} [Wires W] [Fintype Ref] [DecidableEq Ref] (q : ℕ)
    (Z : P.Table → (Digests P → P.Seed) → ProbOracleComp (QPorts W (CutLend P) (CutReply P)) β)
    (ρ : P.Table → (Digests P → P.Seed) → DeviceState (Wires.card W) Ref Unit)
    (first : P.Table → (Digests P → P.Seed) → P.Flight1 → BitVec P.wb)
    (keys : P.Table → (Digests P → P.Seed) → Option P.Flight1)
    (coins : P.Table → (Digests P → P.Seed) → RecvCoins P × SendCoins P),
    (∀ T F, OracleComp.IsCostBounded (portCost bindCost) (Z T F) q) →
    (𝔼 T : P.Table, 𝔼 F : Digests P → P.Seed,
      let r := (coins T F).1
      let st := initialRest (program T) ⟨first T F, F⟩ r (coins T F).2
      packetMass (cutProgram st (keys T F) (Z T F)) (zeroExtend (ρ T F) (Wires.card Empty))
        (fun L h => decide (bad T F L (F (first T F ((keys T F).getD (Receiver.flight1 (program T) r)),h))))) ≤
      (29348 * (2^145 + 1024) / 2^416 : ℝ) * (2*(q:ℝ)+1)^2 + 1/2^336 + 1/2^292

/-- First-check structural bound for a native caller under the reference MLWE profile. -/
theorem referenceFirstCheck (k : PacketKeys reference)
    (program : reference.Table → reference.Table := id) :
    FirstCheckBound reference (fun T F => switchedEvent (fun r => r) k T (Function.curry F)) program := by
  intro W β Ref _ _ _ q Z ρ first keys coins cost
  let unc (f : Digest → Digest → Label) : Digests reference → Label := Function.uncurry f
  let st (T : reference.Table) (f : Digest → Digest → Label) :=
    initialRest (program T) ⟨first T (unc f), unc f⟩ (coins T (unc f)).1 (coins T (unc f)).2
  have bound := referenceNativeSelection k (V := W ⊕ Empty) (Ref := Ref) q
    (fun T f => cutProgram (st T f) (keys T (unc f)) (Z T (unc f)))
    (fun T f => zeroExtend (ρ T (unc f)) (Wires.card Empty))
    (fun T f _ => first T (unc f) ((keys T (unc f)).getD (Receiver.flight1 (program T) (coins T (unc f)).1)))
    (fun T f => cutProgramLocal _ _ (cost T (unc f)))
  refine le_of_eq_of_le (Finset.expect_congr rfl (fun T _ => ?_)) bound
  exact Fintype.expect_equiv (Equiv.curry Digest Digest Label) _ _ (fun _ => rfl)

/-- First-check structural bound for a native caller under the compact MLWE profile. -/
theorem compactFirstCheck (k : PacketKeys compact)
    (program : compact.Table → compact.Table := id) :
    FirstCheckBound compact (fun T F => switchedEvent (fun r => r) k T (Function.curry F)) program := by
  intro W β Ref _ _ _ q Z ρ first keys coins cost
  let unc (f : Digest → Digest → Label) : Digests compact → Label := Function.uncurry f
  let st (T : compact.Table) (f : Digest → Digest → Label) :=
    initialRest (program T) ⟨first T (unc f), unc f⟩ (coins T (unc f)).1 (coins T (unc f)).2
  have bound := compactNativeSelection k (V := W ⊕ Empty) (Ref := Ref) q
    (fun T f => cutProgram (st T f) (keys T (unc f)) (Z T (unc f)))
    (fun T f => zeroExtend (ρ T (unc f)) (Wires.card Empty))
    (fun T f _ => first T (unc f) ((keys T (unc f)).getD (Receiver.flight1 (program T) (coins T (unc f)).1)))
    (fun T f => cutProgramLocal _ _ (cost T (unc f)))
  refine le_of_eq_of_le (Finset.expect_congr rfl (fun T _ => ?_)) bound
  exact Fintype.expect_equiv (Equiv.curry Digest Digest Label) _ _ (fun _ => rfl)
end QromOT.BatchOT.FS
