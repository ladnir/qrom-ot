module

public import QromOT.Security.Passive.SimP.Sim
public import QromOT.Security.OracleSimulation.OutputPads

/-! # Constructing the passive simulator's first four flights through oracle reads -/

@[expose] public section

namespace QromOT.BatchOTq.Compact

open QromOT.BatchOT QromOT.BatchOTq QromOT.BatchOT.Passive QromOT.BatchOT.Passive.Proofs
  QromOT.BatchOTq.Passive QromOT.BatchOTq.Passive.SimP QromOT.BatchOTq.Receiver.Rows
  Cslib Cslib.Quantum Cslib.Crypto.Protocols.UC Cslib.Crypto.Protocols.UC.Quantum

variable {P : Params} {V : Type}

/-- For any chosen tail replacements, the two honest packet read sets determine the packet. -/
theorem tailPacket_congr (H : RowHiding P) (R : Finset P.Row) (sc : SendCoins P)
    (f1 : P.Flight1) (μ : P.Row → ZMod 2 → P.L) (tl : P.Row → ZMod 2 → H.Tail)
    {T T' : P.Table} (h₁ : ∀ a ∈ packetReads f1, T' a = T a)
    (h₂ : ∀ a ∈ packetReads₂ f1 T, T' a = T a) :
    tailPacket H R T' sc f1 μ tl = tailPacket H R T sc f1 μ tl := by
  have hsetup : ∀ i, T'.setup i = T.setup i := fun i =>
    h₁ _ (Finset.mem_union_left _ (Finset.mem_union_left _
      (Finset.mem_image_of_mem _ (Finset.mem_univ i))))
  have hshared : T'.shared = T.shared :=
    h₁ _ (Finset.mem_union_left _ (Finset.mem_union_right _ (Finset.mem_singleton_self _)))
  have hH : ∀ i a, T'.addrH i a (f1 i).1 ((f1 i).2 a) = T.addrH i a (f1 i).1 ((f1 i).2 a) :=
    fun i a => h₁ _ (Finset.mem_union_right _ (Finset.mem_image_of_mem _ (Finset.mem_univ (i, a))))
  have hkey : ∀ i, Sender.key T' f1 i = Sender.key T f1 i := fun i => by
    funext a
    have hF : T'.addrF i a ((f1 i).2 (a + 1) + T.addrH i a (f1 i).1 ((f1 i).2 a)) =
        T.addrF i a ((f1 i).2 (a + 1) + T.addrH i a (f1 i).1 ((f1 i).2 a)) :=
      h₂ _ (Finset.mem_image_of_mem _ (Finset.mem_univ (i, a)))
    simp only [Sender.key, Params.openKey, hH, hF]
  simp only [tailPacket, hsetup, hshared, hkey]

/-- The initial classical transcript retained by the passive simulator. -/
structure PassiveView (P : Params) where
  f1 : P.Flight1
  L : P.Packet
  h : P.Flight2
  ρ : P.Seed
  tg : P.Check → ZMod 2 → ZMod 2
  ab : P.OutSeed
  ζ : P.OutSalt

/-- Attach the two backend tables when comparing a transcript with the audited simulator. -/
def PassiveView.withTables (v : PassiveView P) (T : P.Table) (Hb : P.BindTable) : View P :=
  ⟨T, Hb, v.f1, v.L, v.h, v.ρ, v.tg, v.ab, v.ζ⟩

/-- The check expansion and one known zero-slot address for each check. -/
def zeroTagReads (η : P.Salt) (ρ : P.Seed) : Finset P.Addr :=
  {⟨.checkExp, ρ⟩} ∪ Finset.univ.image fun j : P.Check => (⟨.bit, (η, ρ, j, 0, 0)⟩ : P.Addr)

/-- The hidden tags computed from the known values and the independent random bits. -/
def passiveTags (T : P.Table) (η : P.Salt) (ρ : P.Seed)
    (W : P.Check → ZMod 2 → ZMod 2) :=
  hiddenTags (T.checkExp ρ) (fun j => T.bit η ρ j 0 0) W

private theorem passiveTags_congr (η : P.Salt) (ρ : P.Seed) (W : P.Check → ZMod 2 → ZMod 2)
    {T T' : P.Table} (h : ∀ a ∈ zeroTagReads η ρ, T' a = T a) :
    passiveTags T' η ρ W = passiveTags T η ρ W := by
  have hcv : T'.checkExp ρ = T.checkExp ρ :=
    h _ (Finset.mem_union_left _ (Finset.mem_singleton_self _))
  have hbit : ∀ j, T'.bit η ρ j 0 0 = T.bit η ρ j 0 0 :=
    fun j => h _ (Finset.mem_union_right _ (Finset.mem_image_of_mem _ (Finset.mem_univ j)))
  simp only [passiveTags, hcv, hbit]

variable [Nonempty P.Table]

/-- Read the packet inputs, its digest, and the main-table entries used for zero-column tags. -/
noncomputable def readPassiveView (H : RowHiding P) (n : FirstNonce P) (ρ : P.Seed)
    (ab : P.OutSeed) (sc : SendCoins P) (tl : P.Row → ZMod 2 → H.Tail)
    (W : P.Check → ZMod 2 → ZMod 2) : ProbOracleComp (ROPorts P V) (PassiveView P) := do
  let f1 := firstFlight n
  let L ← readEval dfltTable (packetReads f1) (packetReads₂ f1)
    (fun T => tailPacket H Finset.univ T sc f1 (fun _ _ => 0) tl)
  let h ← readBind L
  let tg ← readEval dfltTable (zeroTagReads sc.η ρ) (fun _ => ∅) (fun T => passiveTags T sc.η ρ W)
  return ⟨f1, L, h, ρ, tg, ab, sc.ζ⟩

/-- The initialized state obtained by reading fixed tables equals the audited state for the same
private draws. The backend state is preserved. -/
theorem runFrom_readPassiveView {ι : Type} {I : ι → Type} {M : Machine I (ROPorts P V)}
    {T : P.Table} {Hb : P.BindTable} {s : M.State} (hr : AnswersReads M T Hb s)
    (H : RowHiding P) (n : FirstNonce P) (ρ : P.Seed) (ab : P.OutSeed) (sc : SendCoins P)
    (tl : P.Row → ZMod 2 → H.Tail) (W : P.Check → ZMod 2 → ZMod 2) :
    (fun x => (SimSt.start (x.1.withTables T Hb), x.2)) <$>
        M.runFrom (readPassiveView H n ρ ab sc tl W) s =
      pure (SimSt.start (viewOf H T Hb n ρ ab sc tl W), s) := by
  simp only [readPassiveView, Machine.runFrom_bind,
    runFrom_readEval hr _ _ _ _ (fun _ h₁ => packetReads₂_congr _ h₁)
      (fun _ h₁ h₂ => tailPacket_congr _ _ _ _ _ _ h₁ h₂),
    pure_bind, runFrom_readBind hr,
    runFrom_readEval hr _ _ (fun _ => ∅) _ (fun _ _ => rfl)
      (fun _ h₁ _ => passiveTags_congr _ _ _ h₁), Machine.runFrom_pure, map_pure]
  rfl

open OracleComp (IsQueryBounded IsCostBounded)

omit [Nonempty P.Table] in
/-- The static packet reads cover one shared setup and at most three cells per row. -/
theorem packetReads_card_le (f1 : P.Flight1) :
    (packetReads f1).card ≤ 3 * Fintype.card P.Row + 1 := by
  unfold packetReads
  refine (Finset.card_union_le _ _).trans ?_
  have h₁ := Finset.card_union_le
    (Finset.univ.image fun i : P.Row => (⟨.setupRow, i⟩ : P.Addr))
    ({⟨.setupShared, ()⟩} : Finset P.Addr)
  have h₂ := Finset.card_image_le (s := (Finset.univ : Finset P.Row))
    (f := fun i => (⟨.setupRow, i⟩ : P.Addr))
  have h₃ := Finset.card_image_le (s := (Finset.univ : Finset (P.Row × ZMod 2)))
    (f := fun x => (⟨.addrH, (x.1, x.2, (f1 x.1).1, (f1 x.1).2 x.2)⟩ : P.Addr))
  simp only [Finset.card_univ, Finset.card_singleton, Fintype.card_prod, ZMod.card] at h₁ h₂ h₃
  omega

omit [Nonempty P.Table] in
/-- The packet's second round reads at most two key cells per row. -/
theorem packetReads₂_card_le (f1 : P.Flight1) (T : P.Table) :
    (packetReads₂ f1 T).card ≤ 2 * Fintype.card P.Row := by
  unfold packetReads₂
  exact Finset.card_image_le.trans (by simp [Nat.mul_comm])

/-- The passive transcript uses at most five lookups per row, one per check, and three more
for the shared setup, digest, and check expansion. -/
theorem readPassiveView_isBounded (H : RowHiding P) (n : FirstNonce P) (ρ : P.Seed)
    (ab : P.OutSeed) (sc : SendCoins P) (tl : P.Row → ZMod 2 → H.Tail)
    (W : P.Check → ZMod 2 → ZMod 2) :
    IsQueryBounded (readPassiveView (V := V) H n ρ ab sc tl W)
      (5 * Fintype.card P.Row + Fintype.card P.Check + 3) := by
  let f1 := firstFlight n
  have htags : (zeroTagReads sc.η ρ).card ≤ 1 + Fintype.card P.Check := by
    unfold zeroTagReads
    exact (Finset.card_union_le _ _).trans (Nat.add_le_add (by simp) (Finset.card_image_le.trans
      (by simp)))
  unfold readPassiveView
  have hpacket := readEval_isBounded (V := V) dfltTable (packetReads f1) (packetReads₂ f1)
    (fun T => tailPacket H Finset.univ T sc f1 (fun _ _ => 0) tl) _ (packetReads₂_card_le f1)
  have hread := readEval_isBounded (V := V) dfltTable (zeroTagReads sc.η ρ) (fun _ => ∅)
    (fun T => passiveTags T sc.η ρ W) 0 (fun _ => by simp)
  refine (hpacket.bind (m := 1 + ((zeroTagReads sc.η ρ).card + 0 + 0)) fun p => ?_).mono ?_
  · have hb : IsQueryBounded (readBind (V := V) p) 1 := IsCostBounded.query _
    exact hb.bind fun _ => hread.bind (m := 0) fun _ => .pure _ _
  · have h := packetReads_card_le f1
    omega

section Initial

variable [Nonempty P.Seed] [Nonempty P.OutSeed] [Nonempty {Δ : P.L // P.π Δ = 1}]
  [Nonempty P.Salt] [Nonempty P.Offset] [Nonempty P.OutSalt]

/-- Sample the passive simulator's private coins and obtain the transcript from the oracle ports. -/
noncomputable def passiveInitReads (encS : ProbComp P.EncCoins) (H : RowHiding P) :
    ProbOracleComp (ROPorts P V) (PassiveView P) := do
  let n ← ProbOracleComp.sample (ProbComp.uniform (FirstNonce P))
  let ρ ← ProbOracleComp.sample (ProbComp.uniform P.Seed)
  let ab ← ProbOracleComp.sample (ProbComp.uniform P.OutSeed)
  let sc ← ProbOracleComp.sample (sendCoinsS P encS)
  let tl ← ProbOracleComp.sample (ProbComp.uniform (P.Row → ZMod 2 → H.Tail))
  let W ← ProbOracleComp.sample (ProbComp.uniform (P.Check → ZMod 2 → ZMod 2))
  readPassiveView H n ρ ab sc tl W

/-- Sampling the two backend tables, running the initialization reads against them, and attaching
the tables for comparison gives the audited initialization as an equality of closed programs. -/
theorem simInit_eq_readFrom {ι : Type} {I : ι → Type} (M : Machine I (ROPorts P V))
    (st₀ : P.Table → P.BindTable → M.State) (h : ∀ T Hb, AnswersReads M T Hb (st₀ T Hb))
    (encS : ProbComp P.EncCoins) (H : RowHiding P) :
    (ProbOracleComp.sample (simInit P encS H) : ProbOracleComp I (SimSt P)) =
      (do
        let t ← ProbOracleComp.sample (RO.init P)
        let st ← M.runFrom (passiveInitReads encS H) (st₀ t.1 t.2)
        return SimSt.start (st.1.withTables t.1 t.2)) := by
  simp only [simInit, RO.init, passiveInitReads, ProbOracleComp.sample_bind,
    ProbOracleComp.sample_pure, bind_assoc, pure_bind]
  congr 1
  funext T
  congr 1
  funext Hb
  iterate 6
    erw [Machine.runFrom_bind, Machine.runFrom_sample, bind_map_left, bind_assoc]
    congr 1
    funext _
  rename_i n ρ ab sc tl W
  have hh := runFrom_readPassiveView (h T Hb) H n ρ ab sc tl W
  have he := congrArg (fun y => Prod.fst <$> y) hh
  simpa only [Functor.map_map, map_pure, bind_pure_comp] using he.symm

/-- The audited table machine provides the required read implementation below every activation. -/
theorem simInit_eq_passiveInitReads (encS : ProbComp P.EncCoins) (H : RowHiding P)
    (O : Type) {L V' : Type} (e : (O ⊕ Empty) ⊕ L ↪ V') :
    (ProbOracleComp.sample (simInit P encS H) : ProbOracleComp (ClosedPorts V') (SimSt P)) =
      (do
        let t ← ProbOracleComp.sample (RO.init P)
        let st ← ((ro P).below O e).runFrom (passiveInitReads encS H) t
        return SimSt.start (st.1.withTables t.1 t.2)) :=
  simInit_eq_readFrom ((ro P).below O e) (fun T Hb => (T, Hb))
    (fun T Hb => answersReads_below O e (T, Hb)) encS H

/-- The complete initialization program charges the sender's row coins and every classical read. -/
theorem passiveInitReads_isBounded {encS : ProbComp P.EncCoins} (H : RowHiding P) {c : ℕ}
    (hc : IsQueryBounded encS c) :
    IsQueryBounded (passiveInitReads (V := V) encS H)
      (Fintype.card P.Row * c + 5 * Fintype.card P.Row + Fintype.card P.Check + 14) := by
  have u (α : Type) [Fintype α] [Nonempty α] :=
    isQueryBounded_sample (spec := ROPorts P V) (uniform_isQueryBounded α)
  have hsc := isQueryBounded_sample (spec := ROPorts P V) (sendCoinsS_isQueryBounded hc)
  exact ((u _).bind fun n => (u _).bind fun ρ => (u _).bind fun ab => hsc.bind fun sc =>
    (u _).bind fun tl => (u _).bind fun W => readPassiveView_isBounded H n ρ ab sc tl W).mono
      (by omega)

end Initial

end QromOT.BatchOTq.Compact
