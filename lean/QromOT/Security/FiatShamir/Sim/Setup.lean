import QromOT.Security.FiatShamir.Sim.Draw

/-! # The switched sender simulator's first-flight write

The simulator draws the public setup rows together with its key coins. It can
therefore answer coherent queries about the programmed keys before any receiver
activation. It samples neither the main table nor either Fiat–Shamir table. -/
noncomputable section
namespace QromOT.BatchOT.FS.SenderReads
open QromOT.BatchOTq Cslib Cslib.Quantum CorruptSender CorruptSender.Proofs
open Cslib.Crypto.Protocols.UC Cslib.Crypto.Protocols.UC.Quantum
variable {P : Params}

structure Setup (P : Params) where
  n : FirstNonce P
  k : P.Row × ZMod 2 → P.KeyCoins
  A : P.Row → P.RowPub

def Setup.write (d : Setup P) : KeyMemory.Write P := fun x =>
  let K := fun i a => P.pubKey (d.A i) (d.k (i,a))
  (Compact.firstWrite (firstFlight d.n) (firstPads d.n) K x).or (Compact.setupWrite d.A x)

theorem Setup.table_eq (d : Setup P) (T : P.Table) :
    effective d.write T = SenderSim.programmed d.n d.k (withSetup T d.A) := by
  change _ = programFirst (withSetup T d.A) (firstFlight d.n) (firstPads d.n)
    (fun i a => P.pubKey (d.A i) (d.k (i,a)))
  rw [Compact.programFirst_eq_patch,Compact.withSetup_eq_patch]
  funext x
  dsimp only [effective,Setup.write]
  cases Compact.firstWrite (firstFlight d.n) (firstPads d.n) _ x <;> rfl

def Setup.attach (d : Setup P) (T : P.Table) (G : P.BindTable) (H : Hashes P) : SenderSim.Private P :=
  {T := effective d.write T,G,H,first := firstFlight d.n,k := Function.curry d.k}

def Setup.sample [Nonempty P.RowPub] (keyS : ProbComp P.KeyCoins) : ProbComp (Setup P) := do
  let n ← ProbComp.uniform (FirstNonce P)
  let k ← samplePi keyS
  let A ← ProbComp.uniform (P.Row → P.RowPub)
  return ⟨n,k,A⟩

variable [Nonempty P.Table] [Nonempty P.RowPub] [Nonempty P.Seed]
theorem setupLaw (keyS : ProbComp P.KeyCoins) :
    (Setup.sample keyS).eval.bind (fun d => (Oracles.tables P).init.eval.map (fun st =>
      d.attach st.1.1 st.1.2 ⟨st.2.1,st.2.2⟩)) = (SenderSim.init keyS).eval := by
  simp only [Setup.sample,Setup.attach,Setup.table_eq,Oracles.tables,Oracles.twoTables,Compact.Parallel.pair,
    SenderSim.init,ProbComp.eval_bind,ProbComp.eval_uniform,ProbComp.eval_pure,
    PMF.map_bind,PMF.pure_map,PMF.bind_bind,PMF.pure_bind]
  conv_lhs => arg 2; ext n; arg 2; ext k; arg 2; ext A; arg 2; ext H; rw [PMF.bind_comm]
  conv_lhs => arg 2; ext n; arg 2; ext k; arg 2; ext A; rw [PMF.bind_comm]
  conv_lhs => arg 2; ext n; arg 2; ext k; rw [PMF.bind_comm]
  conv_lhs => arg 2; ext n; rw [PMF.bind_comm]
  conv_lhs => rw [PMF.bind_comm]
  conv_lhs => arg 2; ext G; arg 2; ext n; arg 2; ext k; arg 2; ext A; rw [PMF.bind_comm]
  conv_lhs => arg 2; ext G; arg 2; ext n; arg 2; ext k; rw [PMF.bind_comm]
  conv_lhs => arg 2; ext G; arg 2; ext n; rw [PMF.bind_comm]
  conv_lhs => arg 2; ext G; rw [PMF.bind_comm]
  conv_lhs => arg 2; ext G; arg 2; ext F; arg 2; ext n; arg 2; ext k; rw [PMF.bind_comm]
  conv_lhs => arg 2; ext G; arg 2; ext F; arg 2; ext n; rw [PMF.bind_comm]
  conv_lhs => arg 2; ext G; arg 2; ext F; rw [PMF.bind_comm]
  conv_rhs => arg 2; ext G; arg 2; ext F; arg 2; ext H; rw [PMF.bind_comm]
  conv_rhs => arg 2; ext G; arg 2; ext F; arg 2; ext H; arg 2; ext n; rw [PMF.bind_comm]
  apply congrArg (PMF.bind _)
  funext G
  apply congrArg (PMF.bind _)
  funext F
  apply congrArg (PMF.bind _)
  funext H
  apply congrArg (PMF.bind _)
  funext n
  apply congrArg (PMF.bind _)
  funext k
  exact Sender.Key.uniform_withSetup (fun T : P.Table => PMF.pure
    ({T := SenderSim.programmed n k T,G,H := ⟨F,H⟩, first := firstFlight n,k := Function.curry k} : SenderSim.Private P))

end QromOT.BatchOT.FS.SenderReads
