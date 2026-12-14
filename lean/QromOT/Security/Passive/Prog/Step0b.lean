module

public import QromOT.Security.Passive.Prog.Draws

/-!
# Step 0b of the passive chain: the cells prescribed at time zero

`step0bP`: the flat real world `W₀P` and the first hybrid `POuter … (PCfg.h0 P)` run every program
alike. With step 0 (`exec_eq_W₀P`), `step0bP_exec`: the real execution with no party corrupted is
the adversary, lifted past the party port, in front of `POuter … h0`.

P0's pilot (`Passive/Pilot.lean`, `step0b_of_init`) proves the activations; this file proves the
initial laws, `step0bP_init : (POuter … h0).init.eval = (W₀P …).init.eval.map ofW`.

## Proof of the initial laws

* **Pointwise** (`eagerOf_h0`): the state of `h0` on the draws `d` is `ofW` of the initial state of
  `W₀P` with the programmed table `T' = d.table h0`, the packet hash, the receiver's coins `d.rc`
  (raw choice, key coins, the pads of branch `bᵢ` of the nonce, seeds) and the sender's coins. On
  `T'`, the real receiver's flight 1 with the coins `d.rc` is `firstFlight d.n`
  (`FirstFlight.recvNonce_program`), and the packet with no row hidden is the honest one
  (`tailPacket_empty`).
* **The law** (`w0P_init_eq`): the draws, reordered (`drawAll_map_eq`), have the packet hash, the
  raw choice and the key coins outside; of the two uniform keys of a row only the one of branch
  `bᵢ + 1` is read (`uniform_keys_branch`); the change of variables `FirstFlight.cellEquiv`
  (`cells_bind`) turns the programmed table and the pads of branch `b` into a uniform table and
  uniform pads; the tails, the correction, `W` and `U` are not read.

The hypothesis `hpad : ∀ x : P.Pad, x + x = 0` (pads under XOR) is the one of the sender's step 1
(`Sender.Prog.step1S`); it is not a field of `Params`.
-/

@[expose] public section

namespace QromOT.BatchOTq.Passive.Prog

open QromOT.BatchOT QromOT.BatchOTq QromOT.BatchOT.Passive QromOT.BatchOT.Passive.Proofs
  QromOT.BatchOT.CorruptSender.Proofs Cslib Cslib.Quantum Cslib.Crypto.Protocols.UC
  Cslib.Crypto.Protocols.UC.Quantum
open QromOT.BatchOTq.Receiver.Rows (RowHiding)

variable {P : Params}

local notation "𝒰" => Cslib.Probability.PMF.uniformOfFintype

/-! ### The state of `h0`, pointwise -/

/-- The initial state of `W₀P` with the tables `T`, `Hb` and the coins `rc`, `sc`. -/
def w0Init (T : P.Table) (Hb : P.BindTable) (rc : RecvCoins P) (sc : SendCoins P) : W0PState P :=
  ⟨RState.init rc, SState.init sc, T, Hb⟩

/-- The keys of `keys = sel` are `FirstFlight.keysOf` with the uniform key of branch `bᵢ + 1`. -/
theorem keys_sel {H : RowHiding P} (d : Draws P H) (T : P.Table) :
    d.keys T .sel = FirstFlight.keysOf d.b d.kc T fun i => d.K i (d.b i + 1) := by
  funext i a
  simp only [Draws.keys, FirstFlight.keysOf]
  split_ifs with h
  · rfl
  · rcases FirstFlight.zmod2_eq_or a (d.b i) with rfl | rfl
    · exact absurd rfl h
    · rfl

/-- The table of `h0`: the cells programmed with the honest key on `bᵢ`. -/
theorem table_h0 {H : RowHiding P} (d : Draws P H) :
    d.table (PCfg.h0 P) = programFirst d.T₀ (firstFlight d.n) (firstPads d.n)
      (FirstFlight.keysOf d.b d.kc d.T₀ fun i => d.K i (d.b i + 1)) := by
  rw [← keys_sel]
  rfl

/-- **On the table of `h0`, the real receiver's flight 1 is `firstFlight n`** (with the pads of
branch `bᵢ` of the nonce, `FirstFlight.recvNonce_program`). -/
theorem flight1_h0 (hpad : ∀ x : P.Pad, x + x = 0) {H : RowHiding P} (d : Draws P H) :
    Receiver.flight1 (d.table (PCfg.h0 P)) d.rc = firstFlight d.n := by
  rw [table_h0, FirstFlight.programFirst_eq_writeCells]
  exact (FirstFlight.flight1_eq_recvNonce d.b d.kc _ _ _ d.ρ d.ab).trans
    (congrArg firstFlight (FirstFlight.recvNonce_program d.b d.kc hpad d.T₀ d.n _))

/-- **The state of `h0` is `ofW` of the initial state of `W₀P`** on the programmed table, the
packet hash and the coins of the draws. -/
theorem eagerOf_h0 (hpad : ∀ x : P.Pad, x + x = 0) (H : RowHiding P) (d : Draws P H) :
    eagerOf H (PCfg.h0 P) d = ofW (w0Init (d.table (PCfg.h0 P)) d.Hb d.rc d.sc) := by
  have hf := flight1_h0 hpad d
  have hL := tailPacket_empty H (d.table (PCfg.h0 P)) d.sc (firstFlight d.n) d.tl
  simp only [ofW, w0Init, eagerC, labC, RState.init, SState.init, rphOf, sphOf]
  rw [hf, ← hL]
  rfl

/-! ### The law -/

section Law

variable [Nonempty P.Table] [Nonempty P.Seed] [Nonempty P.OutSeed]
  [Nonempty {Δ : P.L // P.π Δ = 1}] [Nonempty P.Salt] [Nonempty P.Offset] [Nonempty P.OutSalt]
  (encS : ProbComp P.EncCoins) (keyS : ProbComp P.KeyCoins) (H : RowHiding P)

/-- **The law of step 0b**: the initial state of `W₀P` on the programmed table of `h0`, the packet
hash and the coins of the draws has the initial law of `W₀P`. -/
theorem w0P_init_eq (hpad : ∀ x : P.Pad, x + x = 0) :
    (drawAll P encS keyS H).eval.map
        (fun d => w0Init (d.table (PCfg.h0 P)) d.Hb d.rc d.sc) =
      (W₀P P encS keyS).init.eval := by
  rw [drawAll_map_eq]
  simp only [table_h0, Draws.rc, PMF.bind_const]
  simp only [W₀P, recvCoinsS, ProbComp.eval_bind, ProbComp.eval_uniform, ProbComp.eval_pure,
    PMF.bind_bind, PMF.pure_bind]
  rw [PMF.bind_comm (𝒰 P.Table) (𝒰 P.BindTable)]
  refine congrArg _ (funext fun Hb => ?_)
  rw [PMF.bind_comm (𝒰 P.Table) (𝒰 (P.Row → ZMod 2))]
  refine congrArg _ (funext fun b => ?_)
  rw [PMF.bind_comm (𝒰 P.Table) (samplePi (ι := P.Row) keyS).eval]
  refine congrArg _ (funext fun kc => ?_)
  refine Eq.trans ?_ ((cells_bind hpad b kc fun T z d =>
    (𝒰 P.Seed).bind fun ρ => (𝒰 P.OutSeed).bind fun ab =>
      (sendCoinsS P encS).eval.bind fun sc => PMF.pure (w0Init T Hb ⟨b, kc, z, d, ρ, ab⟩ sc)).trans
      rfl)
  refine congrArg _ (funext fun T₀ => congrArg _ (funext fun n => ?_))
  exact uniform_keys_branch b _ _ fun K => rfl

/-- **The initial laws of step 0b**: the initial law of `h0` is that of `W₀P`, mapped by `ofW`. -/
theorem step0bP_init (hpad : ∀ x : P.Pad, x + x = 0) :
    (POuter P encS keyS H (PCfg.h0 P)).init.eval = (W₀P P encS keyS).init.eval.map ofW := by
  rw [← w0P_init_eq encS keyS H hpad, PMF.map_comp]
  show (init₀ P encS keyS H (PCfg.h0 P)).eval = _
  rw [init₀_eval]
  exact congrArg (fun f => PMF.map f (drawAll P encS keyS H).eval)
    (funext fun d => eagerOf_h0 hpad H d)

variable {WZ : Type} [Wires WZ] {Ref : Type} [Fintype Ref] [DecidableEq Ref] {α : Type}

/-- **Step 0b**: `POuter … h0` and `W₀P` run every program on the routed interface alike. -/
theorem step0bP (hpad : ∀ x : P.Pad, x + x = 0)
    (Y : ProbOracleComp (QPorts WZ (RLend P) (RSpec P)) α)
    (ρ : DeviceState (Wires.card WZ) Ref Unit) :
    (POuter P encS keyS H (PCfg.h0 P)).run Y ρ = (W₀P P encS keyS).run Y ρ :=
  step0b_of_init encS keyS H (step0bP_init encS keyS H hpad) Y ρ

/-- **Steps 0 and 0b, on the execution**: the real execution with no party corrupted is the
adversary, lifted past the party port, in front of the first hybrid `POuter … h0`. -/
theorem step0bP_exec (hpad : ∀ x : P.Pad, x + x = 0) (κ : ℕ) {AdvQ AdvR : Type}
    {LAdv : ℕ → AdvQ → Type}
    (A : QExecAdversary 2 (BatchInput P) (OTOutput P.Output) (NetQ P) (NetR P) AdvQ AdvR
      (fun _ => LP P) (fun _ => LN P) LAdv)
    {β : Type} (Z : ProbOracleComp (QPorts WZ (Sum.elim (LP P) (LAdv κ))
      (execSpec 2 (BatchInput P) (OTOutput P.Output) AdvQ AdvR)) β)
    (ρ : DeviceState (Wires.card WZ) Ref Unit) :
    (qExecMachine (batchOT P encS keyS) A κ ∅).run Z ρ =
      (((A κ ∅).liftRight (LP P) (partySpec 2 (BatchInput P) (OTOutput P.Output))).comp
        (POuter P encS keyS H (PCfg.h0 P))).run Z ρ :=
  exec_eq_POuter_h0_of_init encS keyS H κ (step0bP_init encS keyS H hpad) A Z ρ

end Law

end QromOT.BatchOTq.Passive.Prog
