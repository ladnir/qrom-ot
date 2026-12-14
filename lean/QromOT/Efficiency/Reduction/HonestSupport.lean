import QromOT.Efficiency.Reduction.HonestMachine

namespace QromOT.BatchOT.Global.CertifiedFixed
open Cslib Cslib.Crypto Cslib.Crypto.Protocols.UC
open QromOT.BatchOTq QromOT.BatchOT.FS QromOT.BatchOTq.Compact
open QromOT.BatchOTq.Compact.PassiveReduction QromOT.BatchOTq.Receiver.Rows

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1800000

variable {P : Params} [Nonempty P.Table] {H : RowHiding P}

/-- A warm reducer holds its computed sparse main patch and protocol state. -/
def isWarm (s : State H) : Prop := ∃ r, s = .inr r

private def WarmOnSupport {α : Type} (m : StateT (State H) ProbComp α) (st : State H) : Prop :=
  ∀ u ∈ (m.run st).eval.support, isWarm u.2

omit [Nonempty P.Table] in
private theorem warm_pure {α : Type} (a : α) (s : State H) (h : isWarm s) :
    WarmOnSupport (pure a) s := by
  intro u hu
  rw [StateT.run_pure, ProbComp.eval_pure, PMF.support_pure] at hu
  rcases Set.mem_singleton_iff.mp hu with rfl
  exact h

omit [Nonempty P.Table] in
private theorem warm_bind {α β : Type} {m : StateT (State H) ProbComp α}
    {next : α → StateT (State H) ProbComp β} {s : State H}
    (hm : WarmOnSupport m s) (hn : ∀ a s', isWarm s' → WarmOnSupport (next a) s') :
    WarmOnSupport (m >>= next) s := by
  intro u hu
  rw [StateT.run_bind, ProbComp.eval_bind, PMF.mem_support_bind_iff] at hu
  obtain ⟨⟨a,s'⟩,ha,h⟩ := hu
  exact hn a s' (hm _ ha) _ h

private noncomputable abbrev fixedDelivery (base : FixedTables.Tables P)
    (ch : CorruptSender.Lattice.Challenge P) (i : Fin 2) : StateT (State H) ProbComp (NetR P) :=
  fun s => do
    let (w,v) := readyValue H base.main base.bind ch s
    let (a,v') ← QromOT.BatchOTq.Passive.netC (.deliver i)
      (v.attach QromOT.BatchOTq.dfltTable (fun _ => 0))
    pure (a,.inr (w,Warm.erase v'))

private theorem delivery_warm (base : FixedTables.Tables P)
    (ch : CorruptSender.Lattice.Challenge P) (i : Fin 2) (s : State H) :
    WarmOnSupport (fixedDelivery base ch i) s := by
  intro u hu
  let w := readyValue H base.main base.bind ch s
  let p : ProbComp (NetR P × State H) := do
    let (a,v) ← QromOT.BatchOTq.Passive.netC (.deliver i)
      (w.2.attach QromOT.BatchOTq.dfltTable (fun _ => 0))
    pure (a,.inr (w.1,Warm.erase v))
  change u ∈ p.eval.support at hu
  unfold p at hu
  rw [ProbComp.eval_bind, PMF.mem_support_bind_iff] at hu
  obtain ⟨⟨a,v⟩,_,hu⟩ := hu
  rw [ProbComp.eval_pure, PMF.support_pure] at hu
  rcases Set.mem_singleton_iff.mp hu with rfl
  exact ⟨_,rfl⟩

private theorem fetch_warm (base : FixedTables.Tables P)
    (ch : CorruptSender.Lattice.Challenge P) (s : State H) :
    WarmOnSupport (PassiveExchange.fetch (fixedDelivery base ch)) s := by
  unfold PassiveExchange.fetch
  apply warm_bind (delivery_warm base ch 1 s)
  intro a s' hs
  split
  · apply warm_bind (delivery_warm base ch 0 s')
    intro b s'' hs'
    split
    · apply warm_bind (delivery_warm base ch 1 s'')
      intro c s''' hs''
      split
      · apply warm_bind (delivery_warm base ch 0 s''')
        intro d s'''' hs'''
        split <;> exact warm_pure _ _ hs'''
      · exact warm_pure _ _ hs''
    · exact warm_pure _ _ hs'
  · exact warm_pure _ _ hs

/-- Even when the passive prefix stops at a malformed flight, its first
delivery has warmed the inner reducer. A warm front keeps the same state. -/
theorem honestPreparation_warm (base : FixedTables.Tables P)
    (ch : CorruptSender.Lattice.Challenge P) (s : HonestPublicState H)
    (hs : s.2.isSome → isWarm s.1)
    (r : HonestPublicState H) (hr : r ∈ (honestPreparation H base ch s).support) :
    isWarm r.1 ∧ r.2.isSome := by
  obtain ⟨st,_ | v⟩ := s
  · rw [honestPreparation, PMF.support_map] at hr
    rcases hr with ⟨p,hp,rfl⟩
    change p ∈ ((PassiveReads.smallAt (base.first,(),base.challenge) <$>
      PassiveExchange.fetch (fixedDelivery base ch)).run st).eval.support at hp
    rw [StateT.run_map, ProbComp.eval_map, PMF.support_map] at hp
    rcases hp with ⟨q,hq,rfl⟩
    exact ⟨fetch_warm base ch st q hq, rfl⟩
  · simp only [honestPreparation, prepareHonest, StateT.run_pure, ProbComp.eval_pure,
      PMF.pure_map, PMF.support_pure, Set.mem_singleton_iff] at hr
    rcases hr with rfl
    exact ⟨hs rfl,rfl⟩




/-- Once the prefix has warmed the reducer, the actual local network
operations cannot reset it to cold. -/
theorem scheduleHonest_warm (base : FixedTables.Tables P)
    (ch : CorruptSender.Lattice.Challenge P) (q : ReceiverRuntime.Schedule P)
    (v : PassiveReads.Small P) (s : State H) (hs : isWarm s)
    (x : (Option (FS.Message P) × PassiveReads.Small P) × State H)
    (hx : x ∈ ((scheduleHonest H base ch q v).run s).eval.support) :
    isWarm x.2 := by
  cases q with
  | read i => exact warm_pure _ _ hs x hx
  | inject i m => exact warm_pure _ _ hs x hx
  | deliver i =>
    rw [scheduleHonest, StateT.run_map, ProbComp.eval_map, PMF.support_map] at hx
    obtain ⟨y,hy,rfl⟩ := hx
    change y ∈ ((PassiveExchange.deliveryWith (fixedDelivery base ch) i v).run s).eval.support at hy
    have keep : WarmOnSupport (PassiveExchange.deliveryWith (fixedDelivery base ch) i v) s := by
      obtain ⟨hashes,p,stage,a,b⟩ := v
      cases p with
      | none => exact warm_pure _ _ hs
      | some p =>
        cases stage with
        | keys => rcases fin_two_cases i with rfl|rfl <;> exact warm_pure _ _ hs
        | response => rcases fin_two_cases i with rfl|rfl <;> exact warm_pure _ _ hs
        | rest =>
          unfold PassiveExchange.deliveryWith
          exact warm_bind (delivery_warm base ch i s) fun f s' => warm_pure _ s'
    exact keep y hy

end QromOT.BatchOT.Global.CertifiedFixed
