module

public import QromOT.Security.OracleSimulation.PassiveReduction

/-! # The classical transitions and initial law of the passive lattice reduction -/

@[expose] public section

namespace QromOT.BatchOTq.Compact.PassiveReduction

open QromOT.BatchOT QromOT.BatchOT.CorruptSender QromOT.BatchOT.Passive QromOT.BatchOTq
  QromOT.BatchOTq.Sender QromOT.BatchOTq.Passive QromOT.BatchOTq.Receiver.Rows
  Cslib Cslib.Quantum Cslib.Crypto.Protocols.UC Cslib.Crypto.Protocols.UC.Quantum

variable {P : Params}

@[simp] theorem Warm.erase_attach (s : Warm P) (T : P.Table) (Hb : P.BindTable) :
    Warm.erase (s.attach T Hb) = s := rfl

/-- Attach the oracle state after a single classical transition. -/
def attachResult {α : Type} (T : P.Table) (Hb : P.BindTable) (r : α × PSt P) : α × PSt P :=
  (r.1, (Warm.erase r.2).attach T Hb)

theorem attach_input (i : Fin 2) (x : BatchInput P) (s : Warm P)
    (D T : P.Table) (B Hb : P.BindTable) :
    attachResult T Hb (inputP i x (s.attach D B)) = inputP i x (s.attach T Hb) := by
  rcases s with ⟨v, corr, pad, σ, msgs, rph, sph, rout, sout⟩
  by_cases hi : i = 0 <;> cases x <;> cases σ <;> cases msgs <;>
    simp [inputP, hi, Warm.attach, attachResult, Warm.erase]

theorem attach_send (m : Flight P) (s : Warm P) (D T : P.Table) (B Hb : P.BindTable) :
    attachResult T Hb <$> sendStep (s.attach D B) m = sendStep (s.attach T Hb) m := by
  rcases s with ⟨v, corr, pad, σ, msgs, rph, sph, rout, sout⟩
  cases sph <;> cases m <;> cases msgs <;> try rfl
  simp only [sendStep, Warm.attach, map_bind, map_pure]
  rfl

theorem attach_recv (m : Flight P) (s : Warm P) (D T : P.Table) (B Hb : P.BindTable) :
    attachResult T Hb <$> recvStep (s.attach D B) m = recvStep (s.attach T Hb) m := by
  rcases s with ⟨v, corr, pad, σ, msgs, rph, sph, rout, sout⟩
  cases rph <;> cases m <;> cases σ <;> cases msgs <;> try rfl
  all_goals
    simp only [Passive.recvStep, Warm.attach, map_bind, map_pure]
    rfl

/-- The transcript controls every delivery, including schedules which stop midway. -/
theorem attach_net (q : NetQ P) (s : Warm P) (D T : P.Table) (B Hb : P.BindTable) :
    attachResult T Hb <$> netC q (s.attach D B) = netC q (s.attach T Hb) := by
  cases q with
  | read | inject | ro => rfl
  | deliver i =>
    have hr (T' : P.Table) (B' : P.BindTable) : (s.attach T' B').rout = s.rout := rfl
    have hs (T' : P.Table) (B' : P.BindTable) : (s.attach T' B').sout = s.sout := rfl
    have hp (T' : P.Table) (B' : P.BindTable) : (s.attach T' B').rph = s.rph := rfl
    by_cases hi : i = 0
    · cases h : s.rout <;> simp only [netC, ite_eq_left hi, hr, h]
      · rfl
      · apply attach_send
    · cases h : s.rph <;> cases k : s.sout <;>
        simp only [netC, ite_eq_right hi, hs, hp, h, k] <;> try rfl
      all_goals apply attach_recv

variable [Nonempty P.Table] [Nonempty P.Seed] [Nonempty P.OutSeed]
  [Nonempty {Δ : P.L // P.π Δ = 1}] [Nonempty P.Salt] [Nonempty P.Offset] [Nonempty P.OutSalt]

/-- The table law and the private sampler reconstruct the audited joint draws. -/
theorem drawAll_eq (encS : ProbComp P.EncCoins) (keyS : ProbComp P.KeyCoins) (H : RowHiding P) :
    drawAll P encS keyS H = (do
      let T ← ProbComp.uniform P.Table
      let Hb ← ProbComp.uniform P.BindTable
      let c ← coins encS keyS H
      pure (c.attach T Hb)) := by
  simp only [Passive.drawAll, coins, bind_assoc, pure_bind, Coins.attach]

/-- At zero activations the native initial state contains private coins and both independent
tables. It has not read the challenge. -/
def inline (H : RowHiding P) (st : State H × (P.Table × P.BindTable)) : Key.RState P H :=
  match st.1 with
  | .inl c => .pending (c.attach st.2.1 st.2.2)
  | .inr (w, s) => .running (s.attach (fun x => (w.main x).getD (st.2.1 x)) st.2.2)

theorem init_eq (encS : ProbComp P.EncCoins) (keyS : ProbComp P.KeyCoins) (H : RowHiding P) :
    ((table encS keyS H).init.eval).map (inline H) = (Key.R0P P encS keyS H).init.eval := by
  change ((do
    let t ← (Parallel.pair (tableMain P) (tableBind P)).init
    let s ← (controller encS keyS H).init
    pure (s,t) : ProbComp _).eval).map (inline H) = _
  simp only [Parallel.pair, tableMain, tableBind, RoutedOracle.TableRO, controller, Key.R0P,
    Passive.Key.initR, drawAll_eq, ProbComp.eval_bind, ProbComp.eval_pure, ProbComp.eval_map,
    PMF.map_bind, PMF.pure_map, PMF.bind_bind, PMF.pure_bind, PMF.bind_map, Function.comp_apply]
  apply PMF.bind_comm

end QromOT.BatchOTq.Compact.PassiveReduction
