module

public import CslibFrontier.Crypto.Protocols.UC.Quantum.GlobalSetup

public import EchoOT.BatchOTq.Oracle.Layout
public import CslibFrontier.Crypto.Protocols.UC.Quantum.QueryCoupling
public import CslibFrontier.Computability.QueryComplexity.Quantum.XorOracle

/-!
# The refreshing random oracle `roRefresh`

The random oracle of the receiver's `StepSalt` as a cslib functionality: a `QMachine` with no
register (`QFunctionality`), whose classical state is

  `(cur, spare : Table, Hb : BindTable, ζ : OutSalt, issued : Bool)`.

Its ports (`ROPort`):

* `mainQuery` lends `bits Addr + w` wires and applies the XOR gate of `mainFun cur` to them: the
  coherent main-table query.
* `mainRead a` is a classical read of `cur a`. While `¬issued` it refuses the output-hash addresses.
* `bindQuery` lends `bits Packet + wb` wires and applies the XOR gate of `bindFun Hb`.
* `bindRead p` reads `Hb p`; `bindWrite p v` programs `Hb p := v` (the receiver simulator).
* `refresh` replies `ζ`. The first call overwrites the slice of `ζ` of `cur` by that of `spare` and
  sets both tables to the result, `(outSlice ζ).piecewise spare cur`; later calls change nothing.

The two worlds of the step differ only in the initial law:

* `roSalt` (`saltInit`): `T`, `U`, `Hb`, `ζ` uniform and independent, state `(T, U, Hb, ζ, false)`;
* `roRows` (`rowsInit`): `T`, `Hb`, `ζ` uniform, state `(T, T, Hb, ζ, false)`.

## Main results

* `rowsInit_eval`, `saltInit_eval`: **the init-law swap**. Both initial laws draw `x = (T, U, Hb)`
  uniformly, then a uniform nonce `n`, and start in `sRows x n = (G n, G n, Hb, n, false)`,
  respectively `sSalt x n = (T, U, Hb, n, false)`, where `G n = (outSlice n).piecewise U T`. For
  `roRows` this is a change of variables: for fixed `n`, `(T, U) ↦ (G n, (outSlice n).piecewise T
  U)` is a bijection, so `G n` is uniform.
* `handlerCoupled`: **the activations are coupled** along `ROR`, "side A is `sRows x`, side B is
  `sSalt x`, for some `x`", with constant `2` and cost `1` per `mainQuery`. A coherent query is one
  coupled query: the gates of `G n` and of `T` differ only on the codes of the slice of `n`, which
  are disjoint for distinct `n`, so their energy is at most `2² ‖v‖²`. A refresh makes the two
  sides equal.
-/

@[expose] public section

namespace EchoOT.BatchOTq

open EchoOT.BatchOT Cslib Cslib.Quantum Cslib.Crypto.Protocols.UC.Quantum Cslib.Probability

variable (P : Params)

/-! ### Ports and state -/

/-- The ports of the random oracle. -/
inductive ROPort : Type
  /-- The coherent main-table query. -/
  | mainQuery
  /-- A classical read of the main table at `a`. -/
  | mainRead (a : P.Addr)
  /-- The coherent packet-hash query. -/
  | bindQuery
  /-- A classical read of the packet hash at `p`. -/
  | bindRead (p : P.Packet)
  /-- Programming the packet hash at `p` to `v`. -/
  | bindWrite (p : P.Packet) (v : BitVec P.wb)
  /-- The output-salt refresh. -/
  | refresh

/-- The wires each port lends: the query and response wires of the two coherent ports, none for
the classical ones. -/
abbrev ROPort.lend : ROPort P → Type
  | .mainQuery => Fin (bits P.Addr + P.w)
  | .bindQuery => Fin (bits P.Packet + P.wb)
  | .mainRead _ => Empty
  | .bindRead _ => Empty
  | .bindWrite _ _ => Empty
  | .refresh => Empty

/-- The classical reply of each port. -/
abbrev ROPort.reply : ROPort P → Type
  | .mainQuery => Unit
  | .mainRead a => Option (P.Val a)
  | .bindQuery => Unit
  | .bindRead _ => BitVec P.wb
  | .bindWrite _ _ => Unit
  | .refresh => P.OutSalt

/-- The cost of a call for the step's count `Q`: `1` for a coherent main-table query, `0` for every
other port. -/
def ROPort.cost : ROPort P → ℕ
  | .mainQuery => 1
  | _ => 0

/-- The oracle's state `(cur, spare, Hb, ζ, issued)`. -/
abbrev ROState : Type := P.Table × P.Table × P.BindTable × P.OutSalt × Bool

variable {P}

/-- The reply of `mainRead a`: `none` at an output-hash address before the refresh, else `cur a`. -/
def readReply (a : P.Addr) (s : ROState P) : Option (P.Val a) :=
  if a.1 = .out ∧ s.2.2.2.2 = false then none else some (s.1 a)

/-- The table after the refresh at `ζ`: the slice of `ζ` of `cur` replaced by that of `spare`. -/
def refreshTable (s : ROState P) : P.Table :=
  (outSlice P s.2.2.2.1).piecewise s.2.1 s.1

/-- The step of `refresh`: reply `ζ`; on the first call set both tables to `refreshTable s` and
`issued`, afterwards change nothing. -/
def refreshStep (s : ROState P) : P.OutSalt × ROState P :=
  if s.2.2.2.2 then (s.2.2.2.1, s)
  else (s.2.2.2.1, (refreshTable s, refreshTable s, s.2.2.1, s.2.2.2.1, true))

variable (P)

/-- **The refreshing random oracle**, with initial law `init`. -/
noncomputable def roRefresh (init : ProbComp (ROState P)) :
    QFunctionality (fun _ : Empty => Empty) OracleSpec.empty (ROPort.lend P) (ROPort.reply P) where
  State := ROState P
  init := init
  handle
    | .mainQuery => fun s => do
        let _ ← ProbOracleComp.query (spec := ClosedPorts (Empty ⊕ Fin (bits P.Addr + P.w)))
          (.inl ⟨bits P.Addr + P.w, Function.Embedding.inr, .unitary (xorGate (mainFun P s.1))⟩)
        return ((), s)
    | .mainRead a => fun s => pure (readReply a s, s)
    | .bindQuery => fun s => do
        let _ ← ProbOracleComp.query (spec := ClosedPorts (Empty ⊕ Fin (bits P.Packet + P.wb)))
          (.inl ⟨bits P.Packet + P.wb, Function.Embedding.inr,
            .unitary (xorGate (bindFun P s.2.2.1))⟩)
        return ((), s)
    | .bindRead p => fun s => pure (s.2.2.1 p, s)
    | .bindWrite p v => fun s => pure ((), (s.1, s.2.1, Function.update s.2.2.1 p v, s.2.2.2))
    | .refresh => fun s => pure (refreshStep s)

/-! ### The two initial laws -/

section Init

variable [Nonempty P.Table] [Nonempty P.OutSalt]

/-- `roSalt`'s initial law: `T`, `U`, `Hb`, `ζ` uniform and independent. -/
noncomputable def saltInit : ProbComp (ROState P) := do
  let T ← ProbComp.uniform P.Table
  let U ← ProbComp.uniform P.Table
  let Hb ← ProbComp.uniform P.BindTable
  let ζ ← ProbComp.uniform P.OutSalt
  return (T, U, Hb, ζ, false)

/-- `roRows`'s initial law: `T`, `Hb`, `ζ` uniform and independent, and `spare = cur = T`. -/
noncomputable def rowsInit : ProbComp (ROState P) := do
  let T ← ProbComp.uniform P.Table
  let Hb ← ProbComp.uniform P.BindTable
  let ζ ← ProbComp.uniform P.OutSalt
  return (T, T, Hb, ζ, false)

/-- The salt world's oracle. -/
noncomputable abbrev roSalt := roRefresh P (saltInit P)

/-- The rows world's oracle. -/
noncomputable abbrev roRows := roRefresh P (rowsInit P)

end Init

/-! ### The init-law swap -/

variable {P}

/-- The table of the rows world at nonce `n`: `T` with the slice of `n` taken from `U`. -/
def G (T U : P.Table) (n : P.OutSalt) : P.Table := (outSlice P n).piecewise U T

/-- The rows world's state at `x = (T, U, Hb)` and nonce `n`. -/
def sRows (x : P.Table × P.Table × P.BindTable) (n : P.OutSalt) : ROState P :=
  (G x.1 x.2.1 n, G x.1 x.2.1 n, x.2.2, n, false)

/-- The salt world's state at `x = (T, U, Hb)` and nonce `n`. -/
def sSalt (x : P.Table × P.Table × P.BindTable) (n : P.OutSalt) : ROState P :=
  (x.1, x.2.1, x.2.2, n, false)

section Swap

variable {β : Type}

/-- **Swapping a slice preserves the uniform law**: for independent uniform `T` and `U`, the table
`S.piecewise U T` is uniform, since `(T, U) ↦ (S.piecewise U T, S.piecewise T U)` is a bijection. -/
theorem uniform_bind_piecewise [Nonempty P.Table] (S : Finset P.Addr) (f : P.Table → PMF β) :
    ((PMF.uniformOfFintype P.Table).bind fun T => (PMF.uniformOfFintype P.Table).bind fun U =>
      f (S.piecewise U T)) = (PMF.uniformOfFintype P.Table).bind f := by
  let φ : P.Table × P.Table → P.Table × P.Table := fun p =>
    (S.piecewise p.2 p.1, S.piecewise p.1 p.2)
  have hφ : Function.Involutive φ := by
    rintro ⟨T, U⟩
    refine Prod.ext (funext fun a => ?_) (funext fun a => ?_) <;>
      by_cases ha : a ∈ S <;> simp [φ, Finset.piecewise_eq_of_mem, Finset.piecewise_eq_of_notMem,
          ha]
  have hpair : ∀ g : P.Table × P.Table → PMF β,
      ((PMF.uniformOfFintype P.Table).bind fun T => (PMF.uniformOfFintype P.Table).bind fun U =>
        g (T, U)) = (PMF.uniformOfFintype (P.Table × P.Table)).bind g := by
    intro g
    rw [← PMF.uniformOfFintype_prod, PMF.bind_bind]
    simp only [PMF.bind_map]
    rfl
  have hmap : (PMF.uniformOfFintype (P.Table × P.Table)).map φ =
      PMF.uniformOfFintype (P.Table × P.Table) :=
    PMF.uniformOfFintype_map_equiv hφ.toPerm
  calc ((PMF.uniformOfFintype P.Table).bind fun T => (PMF.uniformOfFintype P.Table).bind fun U =>
        f (S.piecewise U T))
      = (PMF.uniformOfFintype (P.Table × P.Table)).bind fun p => f (φ p).1 :=
        hpair fun p => f (φ p).1
    _ = ((PMF.uniformOfFintype (P.Table × P.Table)).map φ).bind fun p => f p.1 := by
        rw [PMF.bind_map]; rfl
    _ = (PMF.uniformOfFintype (P.Table × P.Table)).bind fun p => f p.1 := by rw [hmap]
    _ = (PMF.uniformOfFintype P.Table).bind f := by
        rw [← hpair fun p => f p.1]
        simp only [PMF.bind_const]

end Swap

section InitLaw

variable [Nonempty P.Table] [Nonempty P.OutSalt]

/-- Four independent draws, the last one moved to the front. -/
private theorem bind_comm₃ {α₁ α₂ α₃ α₄ γ : Type} (p₁ : PMF α₁) (p₂ : PMF α₂) (p₃ : PMF α₃)
    (p₄ : PMF α₄) (k : α₁ → α₂ → α₃ → α₄ → PMF γ) :
    (p₁.bind fun a => p₂.bind fun b => p₃.bind fun c => p₄.bind fun d => k a b c d) =
      p₄.bind fun d => p₁.bind fun a => p₂.bind fun b => p₃.bind fun c => k a b c d := by
  calc (p₁.bind fun a => p₂.bind fun b => p₃.bind fun c => p₄.bind fun d => k a b c d)
      = p₁.bind fun a => p₂.bind fun b => p₄.bind fun d => p₃.bind fun c => k a b c d := by
        congr 1; funext a; congr 1; funext b; exact PMF.bind_comm _ _ _
    _ = p₁.bind fun a => p₄.bind fun d => p₂.bind fun b => p₃.bind fun c => k a b c d := by
        congr 1; funext a; exact PMF.bind_comm _ _ _
    _ = _ := PMF.bind_comm _ _ _

omit [Nonempty P.OutSalt] in
/-- The uniform law of `x = (T, U, Hb)`, as three independent draws. -/
private theorem uniform_triple_bind {γ : Type} (k : P.Table × P.Table × P.BindTable → PMF γ) :
    (PMF.uniformOfFintype (P.Table × P.Table × P.BindTable)).bind k =
      (PMF.uniformOfFintype P.Table).bind fun T => (PMF.uniformOfFintype P.Table).bind fun U =>
        (PMF.uniformOfFintype P.BindTable).bind fun Hb => k (T, U, Hb) := by
  rw [← PMF.uniformOfFintype_prod, ← PMF.uniformOfFintype_prod, PMF.bind_bind]
  simp only [PMF.bind_map, PMF.map_bind, PMF.bind_bind]
  rfl

variable (P) in
/-- **`roSalt`'s initial law** draws `x = (T, U, Hb)` uniformly, then a uniform nonce, and starts
in `sSalt x n`. -/
theorem saltInit_eval :
    (saltInit P).eval = (PMF.uniformOfFintype (P.Table × P.Table × P.BindTable)).bind fun x =>
      (PMF.uniformOfFintype P.OutSalt).map (sSalt x) := by
  rw [uniform_triple_bind]
  simp only [saltInit, ProbComp.eval_bind, ProbComp.eval_uniform, ProbComp.eval_pure]
  rfl

variable (P) in
/-- **The init-law swap**: `roRows`'s initial law draws `x = (T, U, Hb)` uniformly, then a uniform
nonce `n`, and starts in `sRows x n = (G n, G n, Hb, n, false)`. -/
theorem rowsInit_eval :
    (rowsInit P).eval = (PMF.uniformOfFintype (P.Table × P.Table × P.BindTable)).bind fun x =>
      (PMF.uniformOfFintype P.OutSalt).map (sRows x) := by
  rw [uniform_triple_bind]
  simp only [rowsInit, ProbComp.eval_bind, ProbComp.eval_uniform, ProbComp.eval_pure]
  simp only [PMF.map, sRows, Function.comp_def]
  rw [bind_comm₃]
  conv_lhs => arg 2; ext T; rw [PMF.bind_comm]
  rw [PMF.bind_comm]
  congr 1; funext n
  exact (uniform_bind_piecewise (outSlice P n)
    (fun V => (PMF.uniformOfFintype P.BindTable).bind fun Hb => PMF.pure (V, V, Hb, n, false))).symm

end InitLaw

/-! ### The handler coupling -/

/-- The untriggered relation of the two worlds: for some `(T, U, Hb)`, side A (rows) is in
`(G n, G n, Hb, n, false)` and side B (salt) in `(T, U, Hb, n, false)`, for every nonce `n`. -/
def ROR (a b : P.OutSalt → ROState P) : Prop :=
  ∃ T U Hb, ∀ n, a n = (G T U n, G T U n, Hb, n, false) ∧ b n = (T, U, Hb, n, false)

theorem ROR_sRows_sSalt (x : P.Table × P.Table × P.BindTable) : ROR (sRows x) (sSalt x) :=
  ⟨x.1, x.2.1, x.2.2, fun _ => ⟨rfl, rfl⟩⟩

/-- **The energy of a coherent query**: the gates of `G n` and of `T` differ only on the codes of
the slice of `n`, which are disjoint for distinct `n`. -/
theorem mainEnergy (T U : P.Table) :
    SumSqBound (fun n => (xorGate (mainFun P (G T U n)) :
        Matrix (Fin (bits P.Addr + P.w) → Bool) (Fin (bits P.Addr + P.w) → Bool) ℂ) -
      (xorGate (mainFun P T) :
        Matrix (Fin (bits P.Addr + P.w) → Bool) (Fin (bits P.Addr + P.w) → Bool) ℂ)) 2 :=
  sum_norm_sq_xorGate_sub_le (mainFun P T) (fun n => mainFun P (G T U n))
    (fun n => code P.Addr '' ↑(outSlice P n)) code_outSlice_disjoint
    (fun n x hx => mainFun_piecewise_eq n U T x hx)

/-- Before the refresh, a classical read gives the same reply on both sides and for every nonce:
the output hash is refused, and the other domains are untouched by the slice. -/
theorem readReply_eq (T U : P.Table) (Hb : P.BindTable) (a : P.Addr) (n : P.OutSalt) :
    readReply a (G T U n, G T U n, Hb, n, false) = readReply a (T, U, Hb, n, false) := by
  rcases a with ⟨d, x⟩
  by_cases hd : d = .out
  · simp [readReply, hd]
  · simp only [readReply, hd, false_and, ite_false]
    exact congrArg some (piecewise_out hd x n U T)

/-- The reply of a classical read before the refresh does not depend on the nonce. -/
theorem readReply_salt (T U : P.Table) (Hb : P.BindTable) (a : P.Addr) (n : P.OutSalt) :
    readReply a (T, U, Hb, n, false) = if a.1 = .out then none else some (T a) := by
  simp [readReply]

/-- After the refresh both worlds are in `(G n, G n, Hb, n, true)`. -/
theorem refreshStep_eq (T U : P.Table) (Hb : P.BindTable) (n : P.OutSalt) :
    refreshStep (G T U n, G T U n, Hb, n, false) = refreshStep (T, U, Hb, n, false) := by
  simp only [refreshStep, refreshTable, Bool.false_eq_true, ite_false, G, Finset.piecewise_same]

/-- **The activations of the oracle are coupled** along `ROR`, with constant `2` and cost `1` per
coherent main-table query, for every initial law. -/
theorem handlerCoupled (init : ProbComp (ROState P)) :
    (roRefresh P init).HandlerCoupled 2 ROR (ROPort.cost P) := by
  rintro q a b ⟨T, U, Hb, h⟩
  obtain rfl : a = fun n => (G T U n, G T U n, Hb, n, false) := funext fun n => (h n).1
  obtain rfl : b = fun n => (T, U, Hb, n, false) := funext fun n => (h n).2
  have hR : ROR (fun n => (G T U n, G T U n, Hb, n, false)) (fun n => (T, U, Hb, n, false)) :=
    ⟨T, U, Hb, fun _ => ⟨rfl, rfl⟩⟩
  cases q with
  | mainQuery =>
    exact .query (q := 0) Function.Embedding.inr (fun n => xorGate (mainFun P (G T U n)))
      (xorGate (mainFun P T)) (fun n _ => pure ((), (G T U n, G T U n, Hb, n, false)))
      (fun n _ => pure ((), (T, U, Hb, n, false))) (mainEnergy T U)
      (.ret _ _ (Or.inl ⟨⟨(), fun _ => ⟨rfl, rfl⟩⟩, hR⟩))
  | mainRead a =>
    exact .ret (fun n => (readReply a (G T U n, G T U n, Hb, n, false), _))
      (fun n => (readReply a (T, U, Hb, n, false), _))
      (Or.inl ⟨⟨if a.1 = .out then none else some (T a),
        fun n => ⟨(readReply_eq T U Hb a n).trans (readReply_salt T U Hb a n),
          readReply_salt T U Hb a n⟩⟩, hR⟩)
  | bindQuery =>
    exact .same Function.Embedding.inr (xorGate (bindFun P Hb))
      (fun n _ => pure ((), (G T U n, G T U n, Hb, n, false)))
      (fun n _ => pure ((), (T, U, Hb, n, false)))
      (.ret _ _ (Or.inl ⟨⟨(), fun _ => ⟨rfl, rfl⟩⟩, hR⟩))
  | bindRead p =>
    exact .ret _ _ (Or.inl ⟨⟨Hb p, fun _ => ⟨rfl, rfl⟩⟩, hR⟩)
  | bindWrite p v =>
    exact .ret _ _ (Or.inl ⟨⟨(), fun _ => ⟨rfl, rfl⟩⟩,
      ⟨T, U, Function.update Hb p v, fun _ => ⟨rfl, rfl⟩⟩⟩)
  | refresh =>
    exact .done (fun n => congrArg pure (refreshStep_eq T U Hb n)) (HandlerCoupled.post_refl _)

end EchoOT.BatchOTq
