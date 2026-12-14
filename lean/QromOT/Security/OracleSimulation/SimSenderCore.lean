module

public import QromOT.Security.OracleSimulation.SimSenderState
public import QromOT.Security.OracleSimulation.PassiveController
public import QromOT.Security.OracleSimulation.Interchange

/-! # Corrupt-sender simulator over two routed oracles -/

@[expose] public section
namespace QromOT.BatchOTq.Compact.SimSender

open QromOT.BatchOT QromOT.BatchOT.CorruptSender QromOT.BatchOT.CorruptSender.Proofs
  QromOT.BatchOTq QromOT.BatchOTq.Sender QromOT.BatchOTq.Sender.SimS QromOT.BatchOTq.Receiver.Rows
  Cslib Cslib.Quantum Cslib.Crypto.Protocols.UC Cslib.Crypto.Protocols.UC.Quantum
open QromOT.BatchOTq.Receiver.Sim (FLend FSpec FQ FRep callF)
open ReceiverCore (Ports ideal)

variable {P : Params} [Nonempty P.Table] [Nonempty P.OutSeed]

variable {V : Type}

noncomputable def first (s : Memory P) : ProbOracleComp (Ports P V) (NetR P × Memory P) := do
  let K ← ProbOracleComp.simulate (oracle s) (readKeys s)
  let f := some (.f1 (firstFlight s.n))
  return (f, {s with phase := .wait2, out := f, programmed := some K})

/-- The decision reads the digest, header and tag cells determined by the current raw choice.
Only an accepting result draws a correction. -/
noncomputable def decideS (cfg : SimConfig P) (s : Memory P) (h : P.Flight2) (f : P.Flight4) :
    ProbOracleComp (Ports P V) (NetR P × Memory P) := do
  let b ← ProbOracleComp.sample (drawOpt s.b)
  let ab ← ProbOracleComp.sample (drawOpt s.ab)
  let k := fun i a => s.k (i,a)
  let digest ← ProbOracleComp.simulate (oracle s) (readBind f.1)
  let d ← ProbOracleComp.simulate (oracle s)
    (readEval dfltTable (decisionHeader s.ρ) (fun t => decisionTags (t.viewAt f.1.1 s.ρ) s.ρ k f b)
      (fun t => decisionData cfg (t.viewAt f.1.1 s.ρ) k f b ab))
  if decide (digest = h) && formatsOk f.1 && d.1 then
    let u ← ProbOracleComp.sample (ProbComp.uniform (Fin P.n → ZMod 2))
    let out := some (.f5 (ab,u))
    let fin : SimFin P := ⟨u, d.2.1.getD 0, d.2.2⟩
    return (out, {s with b := some b, ab := some ab, phase := .wait6 h f, out := out, fin := some fin})
  else return (none, {s with b := some b, ab := some ab, phase := .aborted h f})

noncomputable def decision (cfg : SimConfig P) (s : Memory P) (h : P.Flight2) (f : P.Flight4) :
    ProbOracleComp (Ports P V) (NetR P × Memory P) := do
  let st ← ideal (.inr .query)
  if recvReady st then
    let r ← decideS cfg s h f
    match r.1 with
    | some _ => return r
    | none =>
      let _ ← ideal (.inr .abort)
      return r
  else return (none, s)

noncomputable def six (s : Memory P) (h : P.Flight2) (f : P.Flight4) (f6 : P.Flight6) :
    ProbOracleComp (Ports P V) (NetR P × Memory P) :=
  match s.fin with
  | some fin => do
    let y ← ProbOracleComp.simulate (oracle s) (readPairs fin f6)
    let _ ← ideal (.inl (0,.send y))
    let _ ← ideal (.inr .deliver)
    return (none, {s with phase := .done h f})
  | none => pure (none, s)

noncomputable def recv (cfg : SimConfig P) (s : Memory P) (m : Flight P) :
    ProbOracleComp (Ports P V) (NetR P × Memory P) :=
  match s.phase, m with
  | .wait2, .f2 h => pure (some (.f3 s.ρ), {s with phase := .wait4 h, out := some (.f3 s.ρ)})
  | .wait4 h, .f4 f => decision cfg s h f
  | .wait6 h f, .f6 f6 => six s h f f6
  | _, _ => pure (none,s)

noncomputable def net (cfg : SimConfig P) : (q : NetQ P) → Memory P →
    ProbOracleComp (Ports P (Empty ⊕ LN P q)) (PassiveR P × Memory P)
  | .deliver i, s =>
    if i = 1 then match s.phase with
      | .start => Prod.map .inr id <$> first s
      | _ => match s.sOut with
        | some m => Prod.map .inr id <$> recv cfg s m
        | none => pure (.inr none,s)
    else pure (.inr none,s)
  | .read i,s => pure (.inr (if i = 0 then s.sOut else s.out),s)
  | .inject i m,s =>
    if i = 0 then Prod.map .inr id <$> recv cfg {s with sOut := some m} m
    else pure (.inr none,s)
  | .ro .mainQuery,s => do
    let _ ← ProbOracleComp.query (spec := Ports P _) (.inr
      ⟨.inr (.inl (.query fun a => (s.write a).isSome)), Function.Embedding.inr⟩)
    let _ ← ProbOracleComp.query (spec := Ports P _) (.inl ⟨_,Function.Embedding.inr,
      .unitary (xorGate (writeAnswer (mainEnc P) (decode P.Addr) s.write))⟩)
    return (.inr none,s)
  | .ro .bindQuery,s => do
    let _ ← ProbOracleComp.query (spec := Ports P _) (.inr
      ⟨.inr (.inr (.query fun _ => false)), Function.Embedding.inr⟩)
    return (.inr none,s)

variable [Nonempty P.Seed]

noncomputable def controller (keyS : ProbComp P.KeyCoins) (cfg : SimConfig P) :
    QMachine Empty (ReceiverCore.Lend P) (ReceiverCore.Reply P) (PassiveL P)
      (netSpec (PassiveQ P) (PassiveR P)) where
  State := Memory P
  init := do
    let n ← ProbComp.uniform (FirstNonce P)
    let k ← samplePi keyS
    let ρ ← ProbComp.uniform P.Seed
    return ⟨n,k,ρ,none,none,.start,none,none,none,none⟩
  handle
    | .inl _ => fun s => pure (.inl none,s)
    | .inr q => net cfg q

noncomputable abbrev withBackends {OA OB : Type} (keyS : ProbComp P.KeyCoins) (cfg : SimConfig P)
    (A : MainOracle P OA) (B : BindOracle P OB) : Simulator P (Empty ⊕ OA ⊕ OB) :=
  (controller keyS cfg).comp (Parallel.keepRight (Parallel.pair A B) (FLend P) (FSpec P))

noncomputable abbrev simSt (keyS : ProbComp P.KeyCoins) (cfg : SimConfig P) :=
  withBackends keyS cfg (tableMain P) (tableBind P)

noncomputable abbrev simSc (keyS : ProbComp P.KeyCoins) (cfg : SimConfig P) :=
  withBackends keyS cfg (compressedMain P) (compressedBind P)

theorem simSc_table_run (keyS : ProbComp P.KeyCoins) (cfg : SimConfig P) (κ : ℕ) (C : Finset (Fin 2)) :
    RunEq (idealWorld (simSc keyS cfg) κ C) (idealWorld (simSt keyS cfg) κ C) :=
  Interchange.idealWorld_congr (controller keyS cfg) (Parallel.congr (main_runEq P) (bind_runEq P)) κ C

end QromOT.BatchOTq.Compact.SimSender
