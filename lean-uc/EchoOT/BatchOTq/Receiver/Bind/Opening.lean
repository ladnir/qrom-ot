module

public import EchoOT.BatchOTq.Receiver.Bind.Family
public import EchoOT.BatchOTq.Receiver.Bind.Uniform

/-!
# Step 2, Opening: side A of the opening step → the opening world

Side A (`WopA`) and side B (`Wop`) of the opening step have one packet hash `K` and one uniform
digest coin `h`: the sender answers flight 1 with `h`, and at flight 4 the packet hash becomes
`update K L h` (the trigger). Before flight 4 the adversary's packet-hash gate is
`(saltSlice η).piecewise U K` on side A, with `U` an independent uniform table, and `K` on side B.
For every program `Y` on the routed interface whose coherent packet-hash queries are at most `Qb`
on every path,

  `|Pr[WopA.run Y ρ ∈ S] − Pr[Wop.run Y ρ ∈ S]| ≤ 2 Qb / √|Salt|`   (`step2`).

## Proof

* `WopA` and `Wop` are one machine `bindWorld P false _` with two inits (S2). The nonce is the
  salt `η`: by `sendCoinsS_resalt` both initial laws draw `x = (T, K, U, h, c)` and a uniform nonce
  `n` (`initOpA_eval`, `initOp_eval`), and start in the families `sA2 x`, `sB2 x` of `famState`.
* The activations are coupled along `R2` (`handlerCoupled2`). The reply to flight 1 is the coin `h`,
  common to all nonces (`DigestCommon` holds by its first case). Side A's gates
  `(saltSlice n).piecewise U K` differ from side B's `K` on the slice of `n` only; the slices are
  disjoint (`bindEnergy`).
* **The trigger** is the sender's flight 4: both sides set `Hb := update K L h` and drop the gate
  `pre`, so their states are equal (the `done` case of `Post`).

**The old flight-3-missing gap is gone.** The old `StepOpening` (`lean/EchoOT/BatchOT/Receiver`)
had a term for runs in which flight 3 never comes (`Receiver/Proofs/Oracle.lean` calls it false,
`Receiver/Proofs/Opening.lean` proves it). Here there is no such case: without flight 3 the sender
never sends flight 4, so the trigger never fires and the two worlds stay in `R2`, and every
coherent packet-hash query, before or after flight 4, is counted by `IsCostBounded`; the bound of
`abs_sub_run_withInit_le` holds for every run.
-/

@[expose] public section

namespace EchoOT.BatchOTq.Receiver.Bind

open EchoOT.BatchOT EchoOT.BatchOTq Cslib Cslib.Quantum Cslib.Crypto.Protocols.UC
  Cslib.Crypto.Protocols.UC.Quantum Cslib.Probability

local notation "𝒰" => PMF.uniformOfFintype

variable {P : Params}

section Step2

/-- Side A's gate at nonce `n`: `U` on the slice of `n`, `K` elsewhere. -/
def gateA (K U : P.BindTable) (n : P.Salt) : P.BindTable := (saltSlice P n).piecewise U K

theorem gateA_of_not_mem (K U : P.BindTable) (n : P.Salt) (L : P.Packet)
    (hL : L ∉ saltSlice P n) : gateA K U n L = K L :=
  Finset.piecewise_eq_of_notMem _ _ _ hL

/-- **The untriggered relation of step 2**: both sides have the packet hash `K` and the digest
coin `h`; side A's gate at nonce `n` is `gateA K U n`, side B's is `K`. -/
def R2 (a b : P.Salt → BState P) : Prop :=
  ∃ s₀ T K U h rOut,
    a = famState s₀ T (fun _ => K) (fun n => some (gateA K U n)) (some h) rOut ∧
    b = famState s₀ T (fun _ => K) (fun _ => none) (some h) rOut

/-- **The activations are coupled** along `R2`, with constant `2` and cost `1` per coherent
packet-hash query, for every initial law. -/
theorem handlerCoupled2 (init : ProbComp (BState P)) :
    (bindWorld P false init).HandlerCoupled 2 R2 (bindCost P) := by
  rintro q a b ⟨s₀, T, K, U, h, rOut, rfl, rfl⟩
  have hd : DigestCommon (fun _ : P.Salt => K) (some h) := Or.inl ⟨h, rfl⟩
  have hR : ∀ s₀' rOut',
      R2 (famState s₀' T (fun _ => K) (fun n => some (gateA K U n)) (some h) rOut')
        (famState s₀' T (fun _ => K) (fun _ => none) (some h) rOut') :=
    fun s₀' rOut' => ⟨s₀', T, K, U, h, rOut', rfl, rfl⟩
  rcases q with ⟨i, x⟩ | y | q
  · exact .ret _ _ (post_input s₀ T _ _ _ (some h) rOut (fun s₀' => hR s₀' rOut) i x)
  · refine .ret _ _ ?_
    exact Or.inl ⟨⟨Sum.inl none, fun _ => ⟨rfl, rfl⟩⟩, hR s₀ rOut⟩
  · have hnet : ∀ q : NetQ P, (∀ c, q ≠ .ro c) → GatesCoupled 2 (HandlerCoupled.Post R2)
        (bindCost P (.inr (.inr q)))
        (fun n => ((bindWorld P false init).handle (.inr (.inr q))).run
          (famState s₀ T (fun _ => K) (fun n => some (gateA K U n)) (some h) rOut n))
        (fun n => ((bindWorld P false init).handle (.inr (.inr q))).run
          (famState s₀ T (fun _ => K) (fun _ => none) (some h) rOut n)) := fun q hq =>
      coupled_net init false q hq _ _ (post_net false s₀ T _ _ _ (some h) rOut hd hR q)
    rcases q with i | i | ⟨i, m⟩ | c
    · exact hnet _ (fun _ h => nomatch h)
    · exact hnet _ (fun _ h => nomatch h)
    · exact hnet _ (fun _ h => nomatch h)
    · rcases c with _ | _
      · exact .same Function.Embedding.inr (xorGate (mainFun P T))
          (fun n _ => pure ((Sum.inr none : RoutedNetR (OTOutput P.Output) (NetR P)),
            famState s₀ T (fun _ => K) (fun n => some (gateA K U n)) (some h) rOut n))
          (fun n _ => pure ((Sum.inr none : RoutedNetR (OTOutput P.Output) (NetR P)),
            famState s₀ T (fun _ => K) (fun _ => none) (some h) rOut n))
          (.ret _ _ (Or.inl ⟨⟨Sum.inr none, fun _ => ⟨rfl, rfl⟩⟩, hR s₀ rOut⟩))
      · exact .query (q := 0) Function.Embedding.inr
          (fun n => xorGate (bindFun P (gateA K U n))) (xorGate (bindFun P K))
          (fun n _ => pure ((Sum.inr none : RoutedNetR (OTOutput P.Output) (NetR P)),
            famState s₀ T (fun _ => K) (fun n => some (gateA K U n)) (some h) rOut n))
          (fun n _ => pure ((Sum.inr none : RoutedNetR (OTOutput P.Output) (NetR P)),
            famState s₀ T (fun _ => K) (fun _ => none) (some h) rOut n))
          (bindEnergy K (gateA K U) (gateA_of_not_mem K U))
          (.ret _ _ (Or.inl ⟨⟨Sum.inr none, fun _ => ⟨rfl, rfl⟩⟩, hR s₀ rOut⟩))

/-! ### The initial laws -/

variable [Nonempty P.Salt] [Nonempty P.Table] [Nonempty {Δ : P.L // P.π Δ = 1}] [Nonempty P.Offset]
  [Nonempty P.OutSalt] (encS : ProbComp P.EncCoins)

/-- The draws of step 2: the main table, the packet hash `K`, the table `U`, the digest coin `h` and
the sender's coins. -/
abbrev X2 (P : Params) := P.Table × P.BindTable × P.BindTable × BitVec P.wb × SendCoins P

variable (P) in
/-- The law of `x = (T, K, U, h, c)`. -/
noncomputable def μ₂ : PMF (X2 P) :=
  (𝒰 P.Table).bind fun T => (𝒰 P.BindTable).bind fun K => (𝒰 P.BindTable).bind fun U =>
    (𝒰 (BitVec P.wb)).bind fun h => (sendCoinsS P encS).eval.map fun c => (T, K, U, h, c)

/-- Side A of step 2 at `x` and nonce `n`. -/
def sA2 (x : X2 P) (n : P.Salt) : BState P :=
  famState (BSnd.init x.2.2.2.2) x.1 (fun _ => x.2.1) (fun n => some (gateA x.2.1 x.2.2.1 n))
    (some x.2.2.2.1) none n

/-- Side B of step 2 at `x` and nonce `n`. -/
def sB2 (x : X2 P) (n : P.Salt) : BState P :=
  famState (BSnd.init x.2.2.2.2) x.1 (fun _ => x.2.1) (fun _ => none) (some x.2.2.2.1) none n

variable (P) in
/-- **Side A's initial law**, with the salt drawn again as the nonce. -/
theorem initOpA_eval :
    (initOpA P encS).eval = (μ₂ P encS).bind fun x => (𝒰 P.Salt).map (sA2 x) := by
  simp only [initOpA, μ₂, ProbComp.eval_bind, ProbComp.eval_uniform, ProbComp.eval_pure,
    PMF.bind_bind, PMF.pure_bind, PMF.map, Function.comp_def]
  refine congrArg _ (funext fun T => congrArg _ (funext fun K => congrArg _ (funext fun U =>
    congrArg _ (funext fun h => ?_))))
  exact sendCoinsS_resalt encS _

variable (P) in
/-- **Side B's initial law** (the opening world's), with the salt drawn again as the nonce; `U` is
drawn and not used. -/
theorem initOp_eval :
    (initOp P encS).eval = (μ₂ P encS).bind fun x => (𝒰 P.Salt).map (sB2 x) := by
  simp only [initOp, μ₂, sB2, ProbComp.eval_bind, ProbComp.eval_uniform, ProbComp.eval_pure,
    PMF.bind_bind, PMF.pure_bind, PMF.map, Function.comp_def, PMF.bind_const]
  refine congrArg _ (funext fun T => congrArg _ (funext fun K => congrArg _ (funext fun h => ?_)))
  exact sendCoinsS_resalt encS _

/-! ### The step -/

variable {WZ : Type} [Wires WZ] {Ref : Type} [Fintype Ref] [DecidableEq Ref] {α : Type}

variable (P) in
/-- **Step 2, Opening**: side A of the opening step and the opening world give every program on
the routed interface, from every state of its wires, probabilities within `2 Qb / √|Salt|` on every
event, where `Qb` bounds its coherent packet-hash queries. -/
theorem step2 (Y : ProbOracleComp (QPorts WZ (RLend P) (RSpec P)) α) {Qb : ℕ}
    (hQ : OracleComp.IsCostBounded (portCost (bindCost P)) Y Qb)
    (ρ : DeviceState (Wires.card WZ) Ref Unit) (S : Set α) :
    |(((WopA P encS).run Y ρ).toOuterMeasure S).toReal -
      (((Wop P encS).run Y ρ).toOuterMeasure S).toReal| ≤
      2 * Qb / √(Fintype.card P.Salt) := by
  rw [mul_comm]
  exact QMachine.abs_sub_run_withInit_le (M := bindWorld P false (initOpA P encS))
    (handlerCoupled2 _) (by norm_num) Y hQ (μ₂ P encS) sA2 sB2
    (fun x => ⟨_, _, _, _, _, _, rfl, rfl⟩) (initOpA P encS) (initOp P encS)
    (initOpA_eval P encS) (initOp_eval P encS) ρ S

end Step2

end EchoOT.BatchOTq.Receiver.Bind
