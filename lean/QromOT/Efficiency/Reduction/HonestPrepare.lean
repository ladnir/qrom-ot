import QromOT.Efficiency.Reduction.HonestAdapter

namespace QromOT.BatchOT.Global.CertifiedFixed
open Cslib Cslib.Quantum Cslib.Crypto.Protocols.UC Cslib.Crypto.Protocols.UC.Quantum RoutedOracle
open QromOT.BatchOTq QromOT.BatchOTq.Compact QromOT.BatchOT.FS
open QromOT.BatchOTq.Compact.PassiveReduction QromOT.BatchOTq.Receiver.Rows

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2500000

variable {P : Params} [Nonempty P.Table] [Nonempty P.Seed] [Nonempty P.OutSeed]
  [Nonempty {Δ : P.L // P.π Δ = 1}] [Nonempty P.Salt] [Nonempty P.Offset] [Nonempty P.OutSalt]

def honestTab (t : FixedTables.Tables P) : PassiveReads.TabState P :=
  (t.first,(),t.challenge)

def exchangePrepare {V : Type} (c : PassiveExchange.Cache P) :
    ProbOracleComp (ReceiverExchange.Ports P V) (PassiveExchange.Ready P) :=
  match c with
  | .ready r => pure r
  | .fresh f => PassiveExchange.install f <$> PassiveExchange.fetch PassiveExchange.deliverCall

/-- Prefix preparation has the same local state and sampling as in the direct
controller, and does not act on the device even at an arbitrary placement. -/
theorem hosted_exchangePrepare {V W Ref : Type} [Wires W] [Fintype Ref] [DecidableEq Ref]
    (encS : ProbComp P.EncCoins) (keyS : ProbComp P.KeyCoins)
    (H : RowHiding P) (base : FixedTables.Tables P) (ch : CorruptSender.Lattice.Challenge P)
    (κ : ℕ) (st : State H) (front : PassiveReads.Cache P)
    (e : V ⊕ Reg ↪ W) (d : DeviceState (Wires.card W) Ref Unit) :
    let K := (fixedGroupedCore encS keyS H base ch κ).host V
    let lift := liftImports (V := V) (LR := ReceiverExchange.InnerL P) (R := ReceiverExchange.InnerSpec P) (LP P) (partySpec 2 (BatchInput P) (OTOutput P.Output))
    ProbOracleComp.runWith (closedHandler W) (ProbOracleComp.simulate (wireMap e) (K.runFrom
        (ProbOracleComp.simulate lift
          (exchangePrepare (PassiveReads.stateMap (front,honestTab base))))
        (st,(base.main,base.bind),ch))) d =
    (honestPreparation H base ch (st,front)).map fun (s',v) =>
      ((PassiveReads.attach (honestTab base) (v.getD
        (PassiveReads.smallAt (honestTab base) none)),s',(base.main,base.bind),ch),d) := by
  intro K lift
  have hi : exchangePrepare (V := V) (PassiveReads.stateMap (front,honestTab base)) =
      PassiveReads.attach (honestTab base) <$> PassiveReads.prepareAt (honestTab base) front := by
    cases front with
    | some p => exact (map_pure _ _).symm
    | none =>
      rw [PassiveReads.stateMap, exchangePrepare, PassiveReads.prepareAt, Functor.map_map]
      apply congrArg (fun f => f <$> PassiveExchange.fetch PassiveExchange.deliverCall)
      funext a
      exact (PassiveReads.attach_initial (honestTab base) a).symm
  rw [hi, ProbOracleComp.simulate_map, Machine.runFrom_map]
  erw [hosted_prepareHonest H encS keyS base ch κ front st]
  simp only [honestPreparation, ProbOracleComp.simulate_map, ProbOracleComp.simulate_sample,
    ProbOracleComp.runWith_map, ProbOracleComp.runWith_sample, Functor.map_map, PMF.map_comp]
  rfl




/-- Factor one actual native adapter activation into its prefix preparation
and a warm run of the same activation. This applies to all scheduler and hash
queries, including malformed transcript and no-party-input cases. -/
theorem honestAdapter_split {W Ref : Type} [Wires W] [Fintype Ref] [DecidableEq Ref]
    (encS : ProbComp P.EncCoins) (keyS : ProbComp P.KeyCoins)
    (H : RowHiding P) (base : FixedTables.Tables P) (ch : CorruptSender.Lattice.Challenge P)
    (κ : ℕ) (st : State H) (front : PassiveReads.Cache P) (q : FS.Query P)
    (e : (Empty ⊕ Reg) ⊕ FS.lend P q ↪ W) (d : DeviceState (Wires.card W) Ref Unit) :
    let M := honestAdapterMachine encS keyS H base ch κ
    let activate r s := ProbOracleComp.runWith (closedHandler W)
      (ProbOracleComp.simulate (wireMap e) ((M.handle (.inr (.inr q))).run
        (r,s,(base.main,base.bind),ch))) d
    activate (PassiveReads.stateMap (front,honestTab base)) st =
      (honestPreparation H base ch (st,front)).bind fun (s,v) =>
        activate (.ready (PassiveReads.attach (honestTab base)
          (v.getD (PassiveReads.smallAt (honestTab base) none)))) s := by
  intro M activate
  let V := Empty ⊕ FS.lend P q
  let lift := liftImports (V := V) (LR := ReceiverExchange.InnerL P) (R := ReceiverExchange.InnerSpec P) (LP P) (partySpec 2 (BatchInput P) (OTOutput P.Output))
  let K := fixedGroupedCore encS keyS H base ch κ
  let placed : V ⊕ Reg ↪ W := (Function.Embedding.sumMap
    (resolve (O := Empty) (Function.Embedding.refl (FS.lend P q))) (Function.Embedding.refl Reg)).trans
      ((((Equiv.sumAssoc (FS.lend P q) Empty Reg).trans
        (Equiv.sumComm _ _)).toEmbedding).trans e)
  let interpret (p : ProbOracleComp (ReceiverExchange.Ports P V)
      (ReceiverExchange.OuterRep P × PassiveExchange.Cache P)) (s : K.State) :=
    ProbOracleComp.runWith (closedHandler W) (ProbOracleComp.simulate (wireMap placed)
      ((K.host V).runFrom (ProbOracleComp.simulate lift p) s)) d
  have placeAct (r : PassiveExchange.Cache P) (s : State H) :
      activate r s = (interpret (PassiveExchange.cachedNet q r) (s,(base.main,base.bind),ch)).map
        (Prod.map (Equiv.prodAssoc _ _ _) id) := by
    unfold activate M honestAdapterMachine
    rw [QMachine.comp_handle_run, QMachine.liftRight_handle_inr, QMachine.host_runFrom_wireMap,
      ProbOracleComp.simulate_map, ProbOracleComp.simulate_map, simulate_wireMap_wireMap,
      simulate_wireMap_wireMap, ProbOracleComp.runWith_map]
    rfl
  let tail (r : PassiveExchange.Ready P) := do
    let (a,r') ← PassiveExchange.net q r
    pure (a,PassiveExchange.Cache.ready r')
  have split (r : PassiveExchange.Cache P) : PassiveExchange.cachedNet q r =
      (exchangePrepare r >>= tail) := by cases r <;> rfl
  rw [placeAct, split]
  unfold interpret
  rw [ProbOracleComp.simulate_bind, Machine.runFrom_bind, ProbOracleComp.simulate_bind,
    ProbOracleComp.runWith_bind]
  erw [hosted_exchangePrepare encS keyS H base ch κ st front placed d]
  rw [PMF.bind_map, PMF.map_bind]
  apply congrArg (PMF.bind _)
  funext x
  obtain ⟨s,v⟩ := x
  change _ = activate _ _
  rw [placeAct]
  rfl

end QromOT.BatchOT.Global.CertifiedFixed
