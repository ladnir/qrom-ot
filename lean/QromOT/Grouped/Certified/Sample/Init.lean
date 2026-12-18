import QromOT.Grouped.Certified.Sample.Coins

/-! # X2a: the initializations of the four-way machines as exact word samplers

The real machine `(E k).real sid (enc k) (key k)` (every corruption set) and the controller's
honest branch initialize their state from the coin pair `realCoins k` (`real_init`,
`honest_init`); the simulator's `Sim.init` initializes from the tape `simTape k` (`sim_init`).

For a state codec whose code of an initial state is a polynomial-time function of the parameter
and the coin word, `init_ppt_of_coins` and `init_ppt_of_tape` give the `init` field of a
`DepQPTCertificate` (`IsPPTOn (encPPTParam n) encBits (fun p => enc <$> init)`). The plain coin
words are `real_init_ppt` and `sim_init_ppt`.
-/

noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1600000
set_option synthInstance.maxSize 4096
namespace QromOT.BatchOT.Grouped.Lattice.FourWay.Sample

open Cslib Cslib.Probability Cslib.Crypto.Protocols.UC Cslib.Crypto.Protocols.UC.Quantum
open Turing.MultiTapeTM ComputableInPolyTime
open QromOT.BatchOTq QromOT.BatchOT.Grouped.Shape
open FS.Growing
open QromOT.BatchOT.Global
open CertifiedNetworkPorts (word)

/-- The initial memory holding a coin pair. -/
def memOf (k : ℕ) (rs : (shape k).Receiver × (shape k).Sender) : (shape k).Memory :=
  { r := rs.1, s := rs.2 }

/-- The simulator tape draw. -/
def simTape (k : ℕ) : ProbComp (Sim.Tape (shape k)) :=
  Sim.Memory.tape <$> Sim.init (enc k) (key k) (shape k)

theorem exact_simTape : Exact tapeCode simTape := simTape_exact

/-- The initial simulator memory holding a tape. -/
def simOf (k : ℕ) (t : Sim.Tape (shape k)) : Sim.Memory (shape k) := { tape := t }

/-- The honest-branch initialization of the controller (and of `E.real`). -/
theorem honest_init (k : ℕ) :
    (do
      let r ← (shape k).receiverCoins (key k)
      let s ← (shape k).senderCoins (enc k)
      return ({ r, s } : (shape k).Memory)) = memOf k <$> realCoins k := by
  simp only [realCoins, map_bind, map_pure]
  rfl

section Real
variable {Sid : Type} (E : ∀ k, (shape k).Encoding Sid) (sid : Sid)

/-- **The real machine's initialization** draws the coin pair, for every corruption set. -/
theorem real_init (k j : ℕ) (C : Finset (Fin 2)) :
    ((E k).real sid (enc k) (key k) j C).init = memOf k <$> realCoins k :=
  honest_init k

/-- The coin words of the real machine's initial state. -/
theorem real_init_ppt :
    IsPPTOn (encPPTParam 2) encBits (fun p =>
      (fun m : (shape p.secParam).Memory => word (coinsCode p.secParam) (m.r, m.s)) <$>
        ((E p.secParam).real sid (enc p.secParam) (key p.secParam) p.secParam p.corrupted).init) :=
  (realCoins_exact.param 2).congr fun p => by
    rw [real_init, Functor.map_map]
    rfl

end Real

/-- **The simulator's initialization** draws the tape. -/
theorem sim_init (k : ℕ) : Sim.init (enc k) (key k) (shape k) = simOf k <$> simTape k := by
  simp only [simTape, Sim.init, map_bind, map_pure]
  rfl

/-- The tape word of the simulator's initial state. -/
theorem sim_init_ppt (n : ℕ) :
    IsPPTOn (encPPTParam n) encBits (fun p =>
      (fun m : Sim.Memory (shape p.secParam) => word (tapeCode p.secParam) m.tape) <$>
        Sim.init (enc p.secParam) (key p.secParam) (shape p.secParam)) :=
  (simTape_exact.param n).congr fun p => by
    simp only [ProbComp.eval_map, PMF.map_comp]
    rfl

/-- **Codec form for the coin pair**: if the initial state is built from the coin pair and its
code is a polynomial-time function of the parameter and the coin word, the encoded
initialization is uniform strict PPT (the `init` field of `DepQPTCertificate`). -/
theorem init_ppt_of_coins {n : ℕ} {M : PPTParam n → Type} (init : ∀ p, ProbComp (M p))
    (encM : ∀ p, M p → List Bool)
    (mk : ∀ p, (shape p.secParam).Receiver × (shape p.secParam).Sender → M p)
    (hinit : ∀ p, (init p).eval = (mk p <$> realCoins p.secParam).eval)
    (f : PPTParam n × List Bool → List Bool)
    (hf : ComputableInPolyTime f (encProd (encPPTParam n) encBits) encBits)
    (henc : ∀ p rs, encM p (mk p rs) = f (p, word (coinsCode p.secParam) rs)) :
    IsPPTOn (encPPTParam n) encBits (fun p => encM p <$> init p) :=
  ((realCoins_exact.param n).map_with (f := fun p w => f (p, w)) hf).congr fun p => by
    simp only [ProbComp.eval_map, hinit p, PMF.map_comp]
    exact congrArg (fun g => PMF.map g (realCoins p.secParam).eval)
      (funext fun rs => (henc p rs).symm)

/-- **Codec form for the simulator tape**, as `init_ppt_of_coins`. -/
theorem init_ppt_of_tape {n : ℕ} {M : PPTParam n → Type} (init : ∀ p, ProbComp (M p))
    (encM : ∀ p, M p → List Bool) (mk : ∀ p, Sim.Tape (shape p.secParam) → M p)
    (hinit : ∀ p, (init p).eval = (mk p <$> simTape p.secParam).eval)
    (f : PPTParam n × List Bool → List Bool)
    (hf : ComputableInPolyTime f (encProd (encPPTParam n) encBits) encBits)
    (henc : ∀ p t, encM p (mk p t) = f (p, word (tapeCode p.secParam) t)) :
    IsPPTOn (encPPTParam n) encBits (fun p => encM p <$> init p) :=
  ((exact_simTape.param n).map_with (f := fun p w => f (p, w)) hf).congr fun p => by
    simp only [ProbComp.eval_map, hinit p, PMF.map_comp]
    exact congrArg (fun g => PMF.map g (simTape p.secParam).eval)
      (funext fun t => (henc p t).symm)

end QromOT.BatchOT.Grouped.Lattice.FourWay.Sample
