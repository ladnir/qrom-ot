module

public import EchoOT.BatchOTq.Sender.Outer
public import EchoOT.BatchOTq.Sender.World
public import EchoOT.BatchOTq.Common.SamplePi
public import EchoOT.BatchOT.Sender.Proofs.FirstFlight
public import CslibFrontier.Probability.PMF.Uniform

/-!
# Step 1 of the corrupt-sender chain: the cells prescribed at time zero

`step1S`: the flat real world `W₀S P keyS` and hybrid 1, `(SOuter P keyS scfg HybCfg.h1).comp
(hashTable P)`, give every program the same law. With step 0 (`exec_eq_W₀S`), the real execution
with the sender corrupted is the adversary in front of hybrid 1 (`step1S_exec`).

## Proof

`QMachine.run_eq_of_kernel` with the deterministic kernel `w0Of` from the flat hybrid 1
(`SFlat … h1.knobs h1`, state `Core P × P.BindTable`) to `W₀S` (state `W0SState P`), under the
invariant `Inv1`.

* **The state map** `w0Of`: the receiver's coins `rcOf c` (the raw choice `b`, the key coins
  `k (i, bᵢ)` of branch `bᵢ`, the pads `z_{i,bᵢ}`, `d_{i,bᵢ}` of the nonce, `ρ`, `ab`), its choice,
  phase and last flight, the table `T`, the packet hash, the sender's last flight. The ghosts
  (`cut`, `dec`, `mark`, `flag₁`, `flag₂`) and the unused coins (`K`, the opposite key coins, the
  rest of the nonce) are forgotten.
* **The invariant** `Inv1`: no pending programming or refresh, eager `b` and `ab`, no `sim` record,
  and, before flight 1, the real receiver's flight 1 on `T` with the coins `rcOf c` is
  `firstFlight n` (`recvNonce_program`).
* **The activations** (`recvStep_sim`, `netStepC_sim`, `step1_handle`): on the invariant every
  classical activation of hybrid 1 is deterministic, and agrees with `W₀S`'s; the decision
  agrees by `honestState_false_eq` (the honest checks with `consistent := false` are
  `Receiver.onFlight4`, propositionally).
* **The initial laws** (`step1_init`): the change of variables `cellEquiv` of the uniform table, the
  nonce and the uniform opposite keys, for fixed `b` and key coins, onto the table, the pads of
  branch `b` and the old cell values, which are averaged away; and the marginal of the key coins
  of branch `b` (`samplePi_branch`, in `Common/SamplePi.lean`).
-/

@[expose] public section

namespace EchoOT.BatchOTq.Sender.Prog

open EchoOT.BatchOT EchoOT.BatchOTq EchoOT.BatchOT.CorruptSender
  EchoOT.BatchOT.CorruptSender.Proofs Cslib Cslib.Quantum Cslib.Crypto.Protocols.UC
  Cslib.Crypto.Protocols.UC.Quantum

variable {P : Params}

/-! ### The honest decision without the consistency requirement -/

/-- **The honest checks without the consistency requirement are the real receiver's**: the
receiver of hybrid 1 decides as `Receiver.onFlight4` with the hash value read at the opening. -/
theorem honestState_false_eq (T : P.Table) (Hb : P.BindTable) (rc : RecvCoins P)
    (e : Option P.Packet) (h : P.Flight2) (f4 : P.Flight4) :
    honestState T rc false e (some h) (some f4) (Hb f4.1) =
      Receiver.onFlight4 T Hb rc (some h) (some f4) := by
  simp only [honestState, Receiver.onFlight4, Receiver.accepts, formatsOk, Bool.not_false,
    Bool.true_or, Bool.and_true]
  exact if_congr Iff.rfl rfl rfl

/-! ### The state map and the invariant -/

section Map

variable [Nonempty P.OutSeed]

/-- The real receiver's coins that a core of hybrid 1 stands for: the raw choice `b`, the key
coins of branch `bᵢ`, the pads `z_{i,bᵢ}` and `d_{i,bᵢ}` of the nonce, the check seed and the
output-map seed. -/
noncomputable def rcOf (c : Core P) : RecvCoins P :=
  ⟨c.b.getD 0, fun i => c.k (i, c.b.getD 0 i), fun i => (c.n i).2.2 (c.b.getD 0 i),
    fun i => (c.n i).2.1 (c.b.getD 0 i), c.ρ, c.ab.getD (Classical.arbitrary _)⟩

/-- **The state map** from the flat hybrid 1 to `W₀S`: it forgets the ghosts and the unused
coins. -/
noncomputable def w0Of (s : Core P × P.BindTable) : W0SState P :=
  ⟨⟨rcOf s.1, s.1.σ, s.1.phase, s.1.out⟩, s.1.T, s.2, s.1.sOut⟩

/-- **The invariant of hybrid 1**: no pending programming or refresh, eager `b` and `ab`, no
`sim` record, and before flight 1 the real receiver's flight 1 is `firstFlight n`. -/
def Inv1 (c : Core P) : Prop :=
  c.prog = false ∧ c.vS = .off ∧ (∃ b, c.b = some b) ∧ (∃ ab, c.ab = some ab) ∧ c.fin = none ∧
    (c.phase = .start → Receiver.flight1 c.T (rcOf c) = firstFlight c.n)

end Map

/-! ### The classical activations -/

section Act

variable [Nonempty P.Table] [Nonempty P.OutSeed] (scfg : SimConfig P)

/-- **The receiver's processing in hybrid 1 is `W₀S`'s**: on the invariant, it is deterministic,
its reply and new state are those of `receiverOn` under `w0Of`, and it keeps the invariant. -/
theorem recvStep_sim (c : Core P) (hc : Inv1 c) (Hb : P.BindTable) (m : Flight P) :
    ∃ c', recvStep scfg HybCfg.h1.knobs c m (tableAns Hb (recvCall c m)) =
        pure (((w0Of (c, Hb)).recv m).1, c') ∧
      w0Of (c', Hb) = ((w0Of (c, Hb)).recv m).2 ∧ Inv1 c' := by
  obtain ⟨T, pr, vS, n, b, k, K, ρ, ab, σ, ph, out, sOut, cut, dec, mark, fl₁, fl₂, fin⟩ := c
  obtain ⟨hpr, hvS, ⟨b₀, hb⟩, ⟨ab₀, hab⟩, hfin, hf1⟩ := hc
  simp only at hpr hvS hb hab hfin hf1
  subst hpr hvS hb hab hfin
  cases ph with
  | start => exact ⟨_, rfl, rfl, rfl, rfl, ⟨_, rfl⟩, ⟨_, rfl⟩, rfl, hf1⟩
  | wait2 =>
    cases m with
    | f2 h => exact ⟨_, rfl, rfl, rfl, rfl, ⟨_, rfl⟩, ⟨_, rfl⟩, rfl, nofun⟩
    | _ => exact ⟨_, rfl, rfl, rfl, rfl, ⟨_, rfl⟩, ⟨_, rfl⟩, rfl, nofun⟩
  | wait4 h =>
    cases m with
    | f4 f4 =>
      cases σ with
      | none => exact ⟨_, rfl, rfl, rfl, rfl, ⟨_, rfl⟩, ⟨_, rfl⟩, rfl, nofun⟩
      | some σ =>
        show ∃ c' : Core P, (pure (honestDecide ⟨T, false, .off, n, some b₀, k, K, ρ, some ab₀,
            some σ, .wait4 h, out, sOut, cut, some (f4, Hb f4.1), _, _, _, none⟩
            ⟨b₀, fun i => k (i, b₀ i), fun _ => 0, fun _ => 0, ρ, ab₀⟩ false h f4 σ (Hb f4.1)) :
              ProbComp (NetR P × Core P)) =
              _ ∧ _
        unfold honestDecide
        rw [honestState_false_eq _ Hb]
        have hO' : ∀ x, Receiver.onFlight4 T Hb (rcOf ⟨T, false, .off, n, some b₀, k, K, ρ,
              some ab₀, some σ, .wait4 h, out, sOut, cut, dec, mark, fl₁, fl₂, none⟩) (some h)
              (some f4) = x →
            Receiver.onFlight4 T Hb ⟨b₀, fun i => k (i, b₀ i), fun _ => 0, fun _ => 0, ρ, ab₀⟩
              (some h) (some f4) = x := fun _ hx => hx
        rcases hO : Receiver.onFlight4 T Hb (rcOf ⟨T, false, .off, n, some b₀, k, K, ρ,
            some ab₀, some σ, .wait4 h, out, sOut, cut, dec, mark, fl₁, fl₂, none⟩) (some h)
            (some f4) with _ | lab
        · simp only [hO' _ hO, W0SState.recv, w0Of, receiverOn, hO]
          exact ⟨_, rfl, rfl, rfl, rfl, ⟨_, rfl⟩, ⟨_, rfl⟩, rfl, nofun⟩
        · simp only [hO' _ hO, W0SState.recv, w0Of, receiverOn, hO]
          exact ⟨_, rfl, rfl, rfl, rfl, ⟨_, rfl⟩, ⟨_, rfl⟩, rfl, nofun⟩
    | _ => exact ⟨_, rfl, rfl, rfl, rfl, ⟨_, rfl⟩, ⟨_, rfl⟩, rfl, nofun⟩
  | wait6 lab =>
    cases m with
    | f6 f6 =>
      cases σ with
      | none => exact ⟨_, rfl, rfl, rfl, rfl, ⟨_, rfl⟩, ⟨_, rfl⟩, rfl, nofun⟩
      | some σ => exact ⟨_, rfl, rfl, rfl, rfl, ⟨_, rfl⟩, ⟨_, rfl⟩, rfl, nofun⟩
    | _ => exact ⟨_, rfl, rfl, rfl, rfl, ⟨_, rfl⟩, ⟨_, rfl⟩, rfl, nofun⟩
  | done o => exact ⟨_, rfl, rfl, rfl, rfl, ⟨_, rfl⟩, ⟨_, rfl⟩, rfl, nofun⟩
  | aborted => exact ⟨_, rfl, rfl, rfl, rfl, ⟨_, rfl⟩, ⟨_, rfl⟩, rfl, nofun⟩

omit [Nonempty P.Table] [Nonempty P.OutSeed] in
private theorem netCall_deliver_one {c : Core P} (h : c.phase ≠ .start) :
    netCall c (.deliver 1) = match c.sOut with
      | some m => recvCall c m
      | none => .idle := by
  obtain ⟨T, pr, vS, n, b, k, K, ρ, ab, σ, ph, out, sOut, cut, dec, mark, fl₁, fl₂, fin⟩ := c
  cases ph <;> first | exact absurd rfl h | rfl

private theorem netStepC_deliver_one {c : Core P} (h : c.phase ≠ .start) (a : HAns P) :
    netStepC scfg HybCfg.h1.knobs c (.deliver 1) a = match c.sOut with
      | some m => recvStep scfg HybCfg.h1.knobs c m a
      | none => pure (none, c) := by
  obtain ⟨T, pr, vS, n, b, k, K, ρ, ab, σ, ph, out, sOut, cut, dec, mark, fl₁, fl₂, fin⟩ := c
  cases ph <;> first | exact absurd rfl h | rfl

omit [Nonempty P.Table] in
private theorem w0sNetC_deliver_one {s : Core P × P.BindTable} (h : s.1.phase ≠ .start) :
    w0sNetC (.deliver 1) (w0Of s) = match s.1.sOut with
      | some m => (w0Of s).recv m
      | none => (none, w0Of s) := by
  obtain ⟨⟨T, pr, vS, n, b, k, K, ρ, ab, σ, ph, out, sOut, cut, dec, mark, fl₁, fl₂, fin⟩, Hb⟩ := s
  cases ph <;> first | exact absurd rfl h | rfl

/-- **A classical network activation of hybrid 1 is `W₀S`'s**: on the invariant, it is
deterministic, its reply and new state are those of `w0sNetC` under `w0Of`, and it keeps the
invariant. -/
theorem netStepC_sim (c : Core P) (hc : Inv1 c) (Hb : P.BindTable) (q : NetQ P) :
    ∃ c', netStepC scfg HybCfg.h1.knobs c q (tableAns Hb (netCall c q)) =
        pure ((w0sNetC q (w0Of (c, Hb))).1, c') ∧
      w0Of (c', Hb) = (w0sNetC q (w0Of (c, Hb))).2 ∧ Inv1 c' := by
  cases q with
  | deliver i =>
    rcases fin_two_cases i with rfl | rfl
    · exact ⟨c, rfl, rfl, hc⟩
    · by_cases hph : c.phase = .start
      · obtain ⟨T, pr, vS, n, b, k, K, ρ, ab, σ, ph, out, sOut, cut, dec, mark, fl₁, fl₂, fin⟩ := c
        obtain ⟨hpr, hvS, ⟨b₀, hb⟩, ⟨ab₀, hab⟩, hfin, hf1⟩ := hc
        simp only at hpr hvS hb hab hfin hf1 hph
        subst hpr hvS hb hab hfin hph
        have e : w0sNetC (.deliver 1) (w0Of (⟨T, false, .off, n, some b₀, k, K, ρ, some ab₀, σ,
            .start, out, sOut, cut, dec, mark, fl₁, fl₂, none⟩, Hb)) =
            (some (.f1 (firstFlight n)), w0Of (⟨T, false, .off, n, some b₀, k, K, ρ, some ab₀, σ,
              .wait2, some (.f1 (firstFlight n)), sOut, cut, dec, mark, fl₁, fl₂, none⟩, Hb)) := by
          rw [← hf1 rfl]
          rfl
        rw [e]
        exact ⟨_, rfl, rfl, rfl, rfl, ⟨_, rfl⟩, ⟨_, rfl⟩, rfl, nofun⟩
      · rw [netCall_deliver_one hph, netStepC_deliver_one scfg hph,
          w0sNetC_deliver_one (s := (c, Hb)) hph]
        cases hs : c.sOut with
        | none => exact ⟨c, rfl, rfl, hc⟩
        | some m => exact recvStep_sim scfg c hc Hb m
  | read i => exact ⟨c, rfl, rfl, hc⟩
  | inject i m =>
    rcases fin_two_cases i with rfl | rfl
    · exact recvStep_sim scfg { c with sOut := some m } hc Hb m
    · exact ⟨c, rfl, rfl, hc⟩
  | ro r => exact ⟨c, rfl, rfl, hc⟩

end Act

/-! ### The activations of hybrid 1 and of `W₀S` -/

section Handle

variable [Nonempty P.Table] [Nonempty P.Seed] [Nonempty P.OutSeed] (keyS : ProbComp P.KeyCoins)
  (scfg : SimConfig P)

omit [Nonempty P.Seed] in
/-- A classical network activation, from the closed forms of the two activations. -/
private theorem classical_handle (q : NetQ P) (c : Core P) (hc : Inv1 c) (Hb : P.BindTable)
    {A : ProbOracleComp (QPorts ((Empty ⊕ Empty) ⊕ RLend P (.inr (.inr q)))
      (fun _ : Empty => Empty) OracleSpec.empty) (RSpec P (.inr (.inr q)) × (Core P × P.BindTable))}
    {B : ProbOracleComp (QPorts ((Empty ⊕ Empty) ⊕ RLend P (.inr (.inr q)))
      (fun _ : Empty => Empty) OracleSpec.empty) (RSpec P (.inr (.inr q)) × W0SState P)}
    (hA : A = (fun r => (Sum.inr r.1, (r.2, Hb))) <$> ProbOracleComp.sample
      (netStepC scfg HybCfg.h1.knobs c q (tableAns Hb (netCall c q))))
    (hB : B = pure (Prod.map Sum.inr id (w0sNetC q (w0Of (c, Hb))))) :
    (fun x => (x.1, w0Of x.2)) <$> A = B ∧
      ∃ c', A = pure ((Sum.inr (w0sNetC q (w0Of (c, Hb))).1, (c', Hb))) ∧ Inv1 c' := by
  obtain ⟨c', h₁, h₂, h₃⟩ := netStepC_sim scfg c hc Hb q
  subst hA hB
  rw [h₁]
  refine ⟨?_, c', rfl, h₃⟩
  rw [show w0sNetC q (w0Of (c, Hb)) = ((w0sNetC q (w0Of (c, Hb))).1, w0Of (c', Hb)) by rw [h₂]]
  rfl

/-- **The activations**: on the invariant, every activation of the flat hybrid 1, with its final
state mapped by `w0Of`, is `W₀S`'s; and it is a program whose final states keep the invariant. -/
theorem step1_handle (q : RIdx P) (s : Core P × P.BindTable) (hs : Inv1 s.1) :
    (fun x => (x.1, w0Of x.2)) <$> ((SFlat P keyS scfg HybCfg.h1.knobs HybCfg.h1).handle q).run s =
      ((W₀S P keyS).handle q).run (w0Of s) := by
  obtain ⟨c, Hb⟩ := s
  rcases q with ⟨i, x⟩ | ⟨i, x⟩ | q
  · rcases fin_two_cases i with rfl | rfl
    · rfl
    · obtain ⟨T, pr, vS, n, b, k, K, ρ, ab, σ, ph, out, sOut, cut, dec, mark, fl₁, fl₂, fin⟩ := c
      cases x with
      | choose σ' => cases σ <;> rfl
      | query => cases ph <;> rfl
      | send _ => rfl
  · rfl
  · cases q with
    | deliver i => exact (classical_handle scfg _ c hs Hb rfl rfl).1
    | read i => exact (classical_handle scfg _ c hs Hb rfl rfl).1
    | inject i m => exact (classical_handle scfg _ c hs Hb rfl rfl).1
    | ro r => cases r <;> rfl

omit [Nonempty P.Table] [Nonempty P.Seed] [Nonempty P.OutSeed] in
private theorem eq_of_mem_runWith_pure {Q : Type} {spec : Q → Type} {τ α : Type}
    (oracle : (q : Q) → StateT τ PMF (spec q)) (y : α) (t : τ) {x : α} {t' : τ}
    (h : (x, t') ∈ (ProbOracleComp.runWith oracle (pure y : ProbOracleComp spec α) t).support) :
    x = y := by
  rw [ProbOracleComp.runWith_pure, PMF.support_pure, Set.mem_singleton_iff] at h
  exact (Prod.mk.inj h).1

omit [Nonempty P.Table] [Nonempty P.Seed] [Nonempty P.OutSeed] in
private theorem eq_of_mem_runWith_bind_pure {Q : Type} {spec : Q → Type} {τ α β : Type}
    (oracle : (q : Q) → StateT τ PMF (spec q)) (p : ProbOracleComp spec β) (y : α) (t : τ)
    {x : α} {t' : τ}
    (h : (x, t') ∈ (ProbOracleComp.runWith oracle (p >>= fun _ => pure y) t).support) :
    x = y := by
  rw [ProbOracleComp.runWith_bind, PMF.mem_support_bind_iff] at h
  obtain ⟨a, -, ha⟩ := h
  exact eq_of_mem_runWith_pure oracle y a.2 ha

/-- **The activations keep the invariant**: every final state of an activation of the flat
hybrid 1 from a state with the invariant has it, against every oracle. -/
theorem step1_keep (q : RIdx P) (s : Core P × P.BindTable) (hs : Inv1 s.1) {τ : Type}
    (oracle : (x : _) → StateT τ PMF (QPorts ((Empty ⊕ Empty) ⊕ RLend P q)
      (fun _ : Empty => Empty) OracleSpec.empty x)) (t : τ) (r : RSpec P q)
    (s' : Core P × P.BindTable) (t' : τ)
    (h : ((r, s'), t') ∈ (ProbOracleComp.runWith oracle
      (((SFlat P keyS scfg HybCfg.h1.knobs HybCfg.h1).handle q).run s) t).support) :
    Inv1 s'.1 := by
  obtain ⟨c, Hb⟩ := s
  rcases q with ⟨i, x⟩ | ⟨i, x⟩ | q
  · have e := eq_of_mem_runWith_pure oracle _ t h
    rw [(Prod.mk.inj e).2]
    rcases fin_two_cases i with rfl | rfl
    · exact hs
    · obtain ⟨T, pr, vS, n, b, k, K, ρ, ab, σ, ph, out, sOut, cut, dec, mark, fl₁, fl₂, fin⟩ := c
      cases x with
      | choose σ' => cases σ <;> exact hs
      | query => exact hs
      | send _ => exact hs
  · have e := eq_of_mem_runWith_pure oracle _ t h
    rw [(Prod.mk.inj e).2]
    exact hs
  · cases q with
    | deliver i =>
      obtain ⟨c', hA, hc'⟩ := (classical_handle scfg (.deliver i) c hs Hb
        (A := ((SFlat P keyS scfg HybCfg.h1.knobs HybCfg.h1).handle _).run (c, Hb))
        (B := ((W₀S P keyS).handle _).run (w0Of (c, Hb))) rfl rfl).2
      rw [hA] at h
      rw [(Prod.mk.inj (eq_of_mem_runWith_pure oracle _ t h)).2]
      exact hc'
    | read i =>
      obtain ⟨c', hA, hc'⟩ := (classical_handle scfg (.read i) c hs Hb
        (A := ((SFlat P keyS scfg HybCfg.h1.knobs HybCfg.h1).handle _).run (c, Hb))
        (B := ((W₀S P keyS).handle _).run (w0Of (c, Hb))) rfl rfl).2
      rw [hA] at h
      rw [(Prod.mk.inj (eq_of_mem_runWith_pure oracle _ t h)).2]
      exact hc'
    | inject i m =>
      obtain ⟨c', hA, hc'⟩ := (classical_handle scfg (.inject i m) c hs Hb
        (A := ((SFlat P keyS scfg HybCfg.h1.knobs HybCfg.h1).handle _).run (c, Hb))
        (B := ((W₀S P keyS).handle _).run (w0Of (c, Hb))) rfl rfl).2
      rw [hA] at h
      rw [(Prod.mk.inj (eq_of_mem_runWith_pure oracle _ t h)).2]
      exact hc'
    | ro cq =>
      cases cq
      · rw [(Prod.mk.inj (eq_of_mem_runWith_bind_pure oracle
          (ProbOracleComp.query (spec := QPorts ((Empty ⊕ Empty) ⊕
            RLend P (.inr (.inr (.ro .mainQuery)))) (fun _ : Empty => Empty) OracleSpec.empty)
            (.inl (mainGateOp P c.T Function.Embedding.inr)))
          ((Sum.inr none : RSpec P (.inr (.inr (.ro .mainQuery)))), (c, Hb)) t h)).2]
        exact hs
      · rw [(Prod.mk.inj (eq_of_mem_runWith_bind_pure oracle
          (ProbOracleComp.query (spec := QPorts ((Empty ⊕ Empty) ⊕
            RLend P (.inr (.inr (.ro .bindQuery)))) (fun _ : Empty => Empty) OracleSpec.empty)
            (.inl (bindGateOp P Hb Function.Embedding.inr)))
          ((Sum.inr none : RSpec P (.inr (.inr (.ro .bindQuery)))), (c, Hb)) t h)).2]
        exact hs

end Handle

/-! ### The initial laws -/

section Init

local notation "𝒰" => Cslib.Probability.PMF.uniformOfFintype

/-- The keys of hybrid 1's cells are the old `game1` keys, with the key coins of branch `b`. -/
theorem keysOf_some (T : P.Table) (b : P.Row → ZMod 2) (k : P.Row × ZMod 2 → P.KeyCoins)
    (K : P.Row → P.Key) :
    keysOf T (some b) k (some K) = FirstFlight.keysOf b (fun i => k (i, b i)) T K := by
  funext i a
  simp only [keysOf, FirstFlight.keysOf, Option.getD_some]
  split_ifs with h
  · rw [h]
  · rfl

variable [Nonempty P.Table] [Nonempty P.Seed] [Nonempty P.OutSeed]

/-- The initial state of `W₀S` from its draws. -/
def wState (T : P.Table) (Hb : P.BindTable) (b : P.Row → ZMod 2) (key : P.Row → P.KeyCoins)
    (z d : P.Row → P.Pad) (ρ : P.Seed) (ab : P.OutSeed) : W0SState P :=
  ⟨RState.init ⟨b, key, z, d, ρ, ab⟩, T, Hb, none⟩

/-- The law of `W₀S`'s initial state for fixed `Hb`, `b` and key coins: uniform table, pads and
seeds. -/
noncomputable def wLaw (Hb : P.BindTable) (b : P.Row → ZMod 2) (key : P.Row → P.KeyCoins) :
    PMF (W0SState P) :=
  (𝒰 P.Table).bind fun T => (𝒰 (P.Row → P.Pad)).bind fun z =>
    (𝒰 (P.Row → P.Pad)).bind fun d => (𝒰 P.Seed).bind fun ρ =>
      (𝒰 P.OutSeed).bind fun ab => PMF.pure (wState T Hb b key z d ρ ab)

/-- `W₀S`'s initial law, with the table drawn after the packet hash and the receiver's choice and
key coins. -/
theorem w0s_init_eval (keyS : ProbComp P.KeyCoins) :
    (W₀S P keyS).init.eval = (𝒰 P.BindTable).bind fun Hb => (𝒰 (P.Row → ZMod 2)).bind fun b =>
      (samplePi keyS).eval.bind fun key => wLaw Hb b key := by
  simp only [W₀S, recvCoinsS, ProbComp.eval_bind, ProbComp.eval_pure, ProbComp.eval_uniform,
    PMF.bind_bind, PMF.pure_bind]
  rw [PMF.bind_comm]
  refine congrArg _ (funext fun Hb => ?_)
  rw [PMF.bind_comm]
  refine congrArg _ (funext fun b => ?_)
  rw [PMF.bind_comm]
  rfl

/-- **The change of variables of the cells** (`cellEquiv`): for fixed `Hb`, `b` and key coins
`kc` of branch `b`, the table with the cells programmed at a uniform nonce, with uniform opposite
keys, and the pads of branch `b` of the nonce, have the law of a uniform table and uniform pads. -/
theorem cells_law (hpad : ∀ x : P.Pad, x + x = 0) (Hb : P.BindTable) (b : P.Row → ZMod 2)
    (kc : P.Row → P.KeyCoins) :
    ((𝒰 P.Table).bind fun T₀ => (𝒰 (FirstNonce P)).bind fun n =>
      (𝒰 (P.Row → P.Key)).bind fun K => (𝒰 P.Seed).bind fun ρ =>
        (𝒰 P.OutSeed).bind fun ab => PMF.pure (wState
          (programFirst T₀ (firstFlight n) (firstPads n) (FirstFlight.keysOf b kc T₀ K)) Hb b kc
          (fun i => (n i).2.2 (b i)) (fun i => (n i).2.1 (b i)) ρ ab)) = wLaw Hb b kc := by
  set H : P.Table × (P.Row → P.Pad) × (P.Row → P.Pad) × FirstFlight.CellVals P →
      PMF (W0SState P) := fun y =>
    (𝒰 P.Seed).bind fun ρ => (𝒰 P.OutSeed).bind fun ab =>
      PMF.pure (wState y.1 Hb b kc y.2.1 y.2.2.1 ρ ab) with hH
  have hL : ∀ T₀ n K, ((𝒰 P.Seed).bind fun ρ => (𝒰 P.OutSeed).bind fun ab => PMF.pure (wState
      (programFirst T₀ (firstFlight n) (firstPads n) (FirstFlight.keysOf b kc T₀ K)) Hb b kc
      (fun i => (n i).2.2 (b i)) (fun i => (n i).2.1 (b i)) ρ ab)) =
      H (FirstFlight.cellEquiv b kc hpad (T₀, n, K)) := by
    intro T₀ n K
    simp only [hH, FirstFlight.cellEquiv, Equiv.coe_fn_mk]
    rw [FirstFlight.programFirst_eq_writeCells]
  simp only [hL]
  rw [show ((𝒰 P.Table).bind fun T₀ => (𝒰 (FirstNonce P)).bind fun n =>
      (𝒰 (P.Row → P.Key)).bind fun K => H (FirstFlight.cellEquiv b kc hpad (T₀, n, K))) =
      (𝒰 (P.Table × FirstNonce P × (P.Row → P.Key))).bind fun x =>
        H (FirstFlight.cellEquiv b kc hpad x) by
    simp only [uniform_prod_bind]]
  rw [Cslib.Probability.PMF.uniformOfFintype_bind_bijective
    (FirstFlight.cellEquiv b kc hpad).bijective (k := H) fun _ => rfl]
  simp only [uniform_prod_bind, hH, PMF.bind_const, wLaw]

end Init

/-! ### Step 1 -/

section Step1

local notation "𝒰" => Cslib.Probability.PMF.uniformOfFintype

/-- Four commuting draws: the last two go first. -/
private theorem bind_swap₂ {α β γ δ ε : Type} (p : PMF α) (q : PMF β) (r : PMF γ) (s : PMF δ)
    (f : α → β → γ → δ → PMF ε) :
    (p.bind fun a => q.bind fun b => r.bind fun c => s.bind fun d => f a b c d) =
      r.bind fun c => s.bind fun d => p.bind fun a => q.bind fun b => f a b c d := by
  calc _ = p.bind fun a => r.bind fun c => s.bind fun d => q.bind fun b => f a b c d := by
          refine congrArg p.bind (funext fun a => ?_)
          rw [PMF.bind_comm]
          refine congrArg r.bind (funext fun c => ?_)
          rw [PMF.bind_comm]
    _ = _ := by
          rw [PMF.bind_comm]
          refine congrArg r.bind (funext fun c => ?_)
          rw [PMF.bind_comm]

variable [Nonempty P.OutSeed]

/-- The state of `W₀S` that the initial core of hybrid 1 stands for. -/
theorem w0Of_coreOf (Hb : P.BindTable) (d : Draws P) :
    w0Of (coreOf HybCfg.h1 d, Hb) = wState (programFirst d.T₀ (firstFlight d.n) (firstPads d.n)
      (FirstFlight.keysOf d.b (fun i => d.k (i, d.b i)) d.T₀ d.K)) Hb d.b
      (fun i => d.k (i, d.b i)) (fun i => (d.n i).2.2 (d.b i)) (fun i => (d.n i).2.1 (d.b i))
      d.ρ d.ab := by
  rw [← keysOf_some]
  rfl

/-- **Every initial core of hybrid 1 has the invariant**: flight 1 of the real receiver on the
programmed table is `firstFlight n` (`recvNonce_program`). -/
theorem inv1_coreOf (hpad : ∀ x : P.Pad, x + x = 0) (d : Draws P) : Inv1 (coreOf HybCfg.h1 d) := by
  refine ⟨rfl, rfl, ⟨d.b, rfl⟩, ⟨d.ab, rfl⟩, rfl, fun _ => ?_⟩
  show Receiver.flight1 (programFirst d.T₀ (firstFlight d.n) (firstPads d.n)
    (keysOf d.T₀ (some d.b) d.k (some d.K))) ⟨d.b, fun i => d.k (i, d.b i),
      fun i => (d.n i).2.2 (d.b i), fun i => (d.n i).2.1 (d.b i), d.ρ, d.ab⟩ = firstFlight d.n
  rw [keysOf_some, FirstFlight.programFirst_eq_writeCells, FirstFlight.flight1_eq_recvNonce,
    FirstFlight.recvNonce_program _ _ hpad]

variable [Nonempty P.Table] [Nonempty P.Seed] (keyS : ProbComp P.KeyCoins) (scfg : SimConfig P)

/-- **The initial laws**: the flat hybrid 1's, mapped by `w0Of`, is `W₀S`'s. -/
theorem step1_init (hpad : ∀ x : P.Pad, x + x = 0) :
    (W₀S P keyS).init.eval = (SFlat P keyS scfg HybCfg.h1.knobs HybCfg.h1).init.eval.bind
      fun s => PMF.pure (w0Of s) := by
  rw [w0s_init_eval]
  simp only [SFlat, initCore, drawAll, ProbComp.eval_bind, ProbComp.eval_pure,
    ProbComp.eval_uniform, ProbComp.eval_map, PMF.map_bind, PMF.pure_map, PMF.bind_bind,
    PMF.pure_bind, w0Of_coreOf, PMF.bind_const]
  refine congrArg _ (funext fun Hb => ?_)
  rw [bind_swap₂]
  refine congrArg _ (funext fun b => ?_)
  rw [← samplePi_branch keyS b (wLaw Hb b)]
  refine congrArg _ (funext fun k => ?_)
  exact (cells_law hpad Hb b fun i => k (i, b i)).symm

/-- Every initial state of the flat hybrid 1 has the invariant. -/
theorem step1_hinit (hpad : ∀ x : P.Pad, x + x = 0) :
    ∀ s ∈ (SFlat P keyS scfg HybCfg.h1.knobs HybCfg.h1).init.eval.support, Inv1 s.1 := by
  intro s hs
  have e : (SFlat P keyS scfg HybCfg.h1.knobs HybCfg.h1).init.eval =
      (ProbComp.uniform P.BindTable).eval.bind fun Hb =>
        (PMF.map (coreOf HybCfg.h1) (drawAll P keyS).eval).bind fun c => PMF.pure (c, Hb) := by
    simp only [SFlat, initCore, ProbComp.eval_bind, ProbComp.eval_pure, ProbComp.eval_map]
  rw [e] at hs
  obtain ⟨Hb, -, hs⟩ := (PMF.mem_support_bind_iff ..).1 hs
  obtain ⟨c, hc, hs⟩ := (PMF.mem_support_bind_iff ..).1 hs
  have hs : s = (c, Hb) := (PMF.mem_support_pure_iff ..).1 hs
  rw [PMF.support_map] at hc
  obtain ⟨d, -, rfl⟩ := hc
  subst hs
  exact inv1_coreOf hpad d

/-- **Step 1, flat**: `W₀S` and the flat hybrid 1 run the same, by the kernel `w0Of`. -/
theorem step1_flat (hpad : ∀ x : P.Pad, x + x = 0) {WZ : Type} [Wires WZ] {Ref : Type}
    [Fintype Ref] [DecidableEq Ref] {α : Type}
    (Z : ProbOracleComp (QPorts WZ (RLend P) (RSpec P)) α)
    (ρ : DeviceState (Wires.card WZ) Ref Unit) :
    (W₀S P keyS).run Z ρ = (SFlat P keyS scfg HybCfg.h1.knobs HybCfg.h1).run Z ρ :=
  QMachine.run_eq_of_kernel (W₀S P keyS) (SFlat P keyS scfg HybCfg.h1.knobs HybCfg.h1)
    (fun s => Inv1 s.1) (fun s => PMF.pure (w0Of s))
    (fun q (s : Core P × P.BindTable) hs τ oracle t => by
      refine (PMF.pure_bind _ _).trans ?_
      refine (congrArg (fun p => ProbOracleComp.runWith oracle p t)
        (step1_handle keyS scfg q s hs).symm).trans ?_
      refine (ProbOracleComp.runWith_map ..).trans ?_
      refine Eq.trans ?_ (congrArg (PMF.bind _) (funext fun x =>
        (PMF.pure_map (fun s₁ => ((x.1.1, s₁), x.2)) (w0Of x.1.2)).symm))
      rfl)
    (fun q (s : Core P × P.BindTable) hs τ oracle t r s' t' h =>
      step1_keep keyS scfg q s hs oracle t r s' t' h)
    (step1_init keyS scfg hpad) (step1_hinit keyS scfg hpad) Z ρ

/-- **Step 1**: `W₀S` runs as hybrid 1 over the plain packet hash, against every program. -/
theorem step1S (hpad : ∀ x : P.Pad, x + x = 0) {WZ : Type} [Wires WZ] {Ref : Type}
    [Fintype Ref] [DecidableEq Ref] {α : Type}
    (Z : ProbOracleComp (QPorts WZ (RLend P) (RSpec P)) α)
    (ρ : DeviceState (Wires.card WZ) Ref Unit) :
    (W₀S P keyS).run Z ρ = ((SOuter P keyS scfg HybCfg.h1).comp (hashTable P)).run Z ρ := by
  rw [SOuter_comp_hashTable_run]
  exact step1_flat keyS scfg hpad Z ρ

variable [Nonempty {Δ : P.L // P.π Δ = 1}] [Nonempty P.Salt] [Nonempty P.Offset]
  [Nonempty P.OutSalt]
  (encS : ProbComp P.EncCoins) (κ : ℕ)

variable (P) in
/-- **Step 1, on the execution**: the real execution with the sender corrupted is the adversary
in front of hybrid 1 over the plain packet hash (with step 0, `exec_eq_W₀S`). -/
theorem step1S_exec (hpad : ∀ x : P.Pad, x + x = 0) {AdvQ AdvR : Type} {LAdv : ℕ → AdvQ → Type}
    (A : QExecAdversary 2 (BatchInput P) (OTOutput P.Output) (NetQ P) (NetR P) AdvQ AdvR
      (fun _ => LP P) (fun _ => LN P) LAdv)
    {WZ : Type} [Wires WZ] {Ref : Type} [Fintype Ref] [DecidableEq Ref] {β : Type}
    (Z : ProbOracleComp (QPorts WZ (Sum.elim (LP P) (LAdv κ))
      (execSpec 2 (BatchInput P) (OTOutput P.Output) AdvQ AdvR)) β)
    (ρ : DeviceState (Wires.card WZ) Ref Unit) :
    (qExecMachine (batchOT P encS keyS) A κ {0}).run Z ρ =
      (((A κ {0}).liftRight (LP P) (partySpec 2 (BatchInput P) (OTOutput P.Output))).comp
        ((SOuter P keyS scfg HybCfg.h1).comp (hashTable P))).run Z ρ := by
  rw [exec_eq_W₀S P encS keyS κ A Z ρ]
  exact QMachine.run_comp_congr _ (fun Y σ => step1S keyS scfg hpad Y σ) Z ρ

end Step1

end EchoOT.BatchOTq.Sender.Prog
