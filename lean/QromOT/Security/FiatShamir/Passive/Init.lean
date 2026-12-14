import QromOT.Security.FiatShamir.Passive.Schedule

/-! # Initial laws of the passive coupling -/
noncomputable section
namespace QromOT.BatchOT.FS.PassiveExchange
open QromOT.BatchOTq Cslib Cslib.Quantum Cslib.Crypto.Protocols.UC Cslib.Crypto.Protocols.UC.Quantum
open QromOT.BatchOTq.Passive (W0PState W₀P)
variable {P : Params} [Nonempty P.Table] [Nonempty P.Seed] [Nonempty P.OutSeed]
  [Nonempty {Δ : P.L // P.π Δ = 1}] [Nonempty P.Salt] [Nonempty P.Offset] [Nonempty P.OutSalt]

def sampleTape (encS : ProbComp P.EncCoins) (keyS : ProbComp P.KeyCoins) : ProbComp (Tape P) := do
  let (T,G) ← RO.init P
  let first ← ProbComp.uniform (P.Flight1 → BitVec P.wb)
  let challenge ← ProbComp.uniform (Digests P → P.Seed)
  let r ← recvCoinsS P keyS
  let s ← sendCoinsS P encS
  let unused ← ProbComp.uniform P.Seed
  return ⟨T,G,⟨first,challenge⟩,r,s,unused⟩

def wrapped (encS : ProbComp P.EncCoins) (keyS : ProbComp P.KeyCoins) :=
  ((adapter (P := P)).liftRight (LP P) (partySpec 2 (BatchInput P) (OTOutput P.Output))).comp (W₀P P encS keyS)

def startInner (t : Tape P) : Cache P × W0PState P := (.fresh t.H,initial t.T t.G t.r t.s none none)

theorem innerInit (encS : ProbComp P.EncCoins) (keyS : ProbComp P.KeyCoins) :
    (wrapped encS keyS).init.eval = (sampleTape encS keyS).eval.map startInner := by
  simp only [wrapped,QMachine.comp,QMachine.liftRight,adapter,W₀P,sampleTape,RO.init,
    ProbComp.eval_bind,ProbComp.eval_pure,ProbComp.eval_uniform,PMF.bind_bind,PMF.pure_bind,
    PMF.map_bind,PMF.pure_map,startInner,initial,PMF.bind_const]
  refine congrArg _ (funext fun T => congrArg _ (funext fun G => ?_))
  conv_lhs => arg 2; ext r; rw [PMF.bind_comm]; arg 2; ext F; rw [PMF.bind_comm]
  conv_lhs => rw [PMF.bind_comm]; arg 2; ext F; rw [PMF.bind_comm]
  rfl

omit [Nonempty P.Table] [Nonempty {Δ : P.L // P.π Δ = 1}] [Nonempty P.Salt] [Nonempty P.Offset] [Nonempty P.OutSalt] in
private theorem redraw {α : Type} (keyS : ProbComp P.KeyCoins) (k : RecvCoins P → PMF α) :
    (recvCoinsS P keyS).eval.bind k =
    (recvCoinsS P keyS).eval.bind fun r => (Cslib.Probability.PMF.uniformOfFintype P.Seed).bind fun u =>
      k {r with ρ := u} := by
  simp only [recvCoinsS,ProbComp.eval_bind,ProbComp.eval_uniform,ProbComp.eval_pure,PMF.bind_bind,PMF.pure_bind]
  refine congrArg _ (funext fun b => congrArg _ (funext fun k' => congrArg _ (funext fun z =>
    congrArg _ (funext fun d => ?_))))
  rw [PMF.bind_const,PMF.bind_comm]

theorem realInit (encS : ProbComp P.EncCoins) (keyS : ProbComp P.KeyCoins) (κ : ℕ) :
    ((protocol P encS keyS κ ∅).routeCorrupt ∅).init.eval =
      (sampleTape encS keyS).eval.map (fun t => realState t {}) := by
  simp only [QMachine.routeCorrupt, protocol,sampleTape,RO.init,ProbComp.eval_bind,ProbComp.eval_pure,
    ProbComp.eval_uniform,PMF.bind_bind,PMF.pure_bind,PMF.map_bind,PMF.pure_map]
  refine congrArg _ (funext fun T => congrArg _ (funext fun G => congrArg _ (funext fun F => ?_)))
  conv_lhs => rw [PMF.bind_comm]; arg 2; ext r; rw [PMF.bind_comm]
  conv_rhs => rw [PMF.bind_comm]; arg 2; ext r; rw [PMF.bind_comm]
  conv_lhs => rw [PMF.bind_comm]
  conv_rhs => rw [PMF.bind_comm]
  refine congrArg _ (funext fun s => ?_)
  let next (H : Hashes P) (r : RecvCoins P) := (Cslib.Probability.PMF.uniformOfFintype P.Seed).bind fun u =>
    PMF.pure ({ T := T, bind := G, H := H, r := { r with ρ := u }, s := s } : State P)
  refine Eq.trans ?_ (initialLaw T G F s keyS next)
  rw [redraw keyS]
  simp only [next,tableLaw]
  refine congrArg _ (funext fun r => ?_)
  rw [PMF.bind_comm]

end QromOT.BatchOT.FS.PassiveExchange
