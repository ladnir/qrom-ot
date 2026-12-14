import EchoOT.BatchOT.Global.AuthenticatedAbsorb
import CslibFrontier.Crypto.Protocols.UC.Quantum.ComputationalGlobal
import CslibFrontier.Crypto.Protocols.UC.Quantum.QPT.AdviceLink

/-! # Advice and the two stamped caller interfaces

Fixing the auxiliary family fixes the environment's initial quantum state.
Absorbing the adversary interleaves fresh zero wires; only the original
register requires advice. The public setup is still outside the caller.
-/

noncomputable section
namespace Cslib.Crypto.Protocols.UC.Quantum.Computational.Global

open Cslib.Quantum Cslib.Probability Turing.MultiTapeTM DepWordInterface
open Cslib.Crypto.Protocols.UC.GlobalPort
open EchoOT.BatchOT.Global.AuthenticatedAbsorb (outer joint)

variable {n : ℕ} {d : Deployment n} {B : Boundary n} {N : Network}
    {p : Profile d B N} {A : Adversary d B N} {C : Corruptions n} {Z : Tester d B C}

abbrev stamped (Z : Tester d B C) :=
  DepQEnvironmentOn.diagonal (fun k =>
    Quantum.GlobalPort.bindEnv (LG := d.lend k) (B := d.reply k)
      (outside (d.held k) (d.owner k) C) (Z k))

abbrev lift (A : Adversary d B N) := fun k C => outer (A k) C k

abbrev imports (p : Profile d B N) :=
  (B.party.words.sum p.network.words).sum d.port.words

abbrev exports (d : Deployment n) (B : Boundary n) :=
  (B.party.words.sum B.control.words).sum d.port.words

abbrev liftQPT (p : Profile d B N) (A : Adversary d B N) :=
  QMachine.IsDepQPTFamily (lift A) (imports p) (exports d B)
    (lendSum (lendSum B.party.lend p.network.lend) d.port.lend)
    (lendSum (lendSum B.party.lend B.control.lend) d.port.lend)

abbrev absorbed (A : Adversary d B N) (Z : Tester d B C) :=
  DepQEnvironmentOn.diagonal (fun k => joint (A k) C (Z k))

def fixedCaller (A : Adversary d B N) (Z : Tester d B C) (z : ℕ → List Bool) :=
  { absorbed A Z with init := fun k _ => (absorbed A Z).init k (z k) }

/-- The advised link is the actual absorbed caller, including every stamped
setup call. No additional quantum state depends on the challenge input. -/
theorem Profile.Tests.advised_absorption (hZ : p.Tests A C Z)
    (hM : liftQPT p A) (z : ℕ → List Bool)
    (hcap : DepReplyCap (lift A) (imports p) (exports d B)
      (lendSum (lendSum B.party.lend p.network.lend) d.port.lend) C (stamped Z)) :
    ∃ a : QuantumAdvice, (fixedCaller A Z z).IsQPTWithAdvice (imports p)
      (lendSum (lendSum B.party.lend p.network.lend) d.port.lend) a.interleave := by
  obtain ⟨a,ha⟩ := hZ.1.specialize z
  refine ⟨a, ha.link_of_reachable hM C ?_⟩
  exact hcap

/-- Only the response sizes matter. The caller may submit a programming
list of arbitrary length. -/
theorem cap_of_reply_polynomial (A : Adversary d B N) (Z : Tester d B C)
    (p : Profile d B N) (b : Polynomial ℕ)
    (hb : ∀ k q r, ((exports d B).reply k q r).length ≤ b.eval k) :
    DepReplyCap (lift A) (imports p) (exports d B)
      (lendSum (lendSum B.party.lend p.network.lend) d.port.lend) C (stamped Z) := by
  apply DepReplyCap.of_global
  have hsec : ComputableInPolyTime (fun p : PPTParam n => p.secParam) (encPPTParam n) encUnary := by
    fun_prop
  exact ⟨fun p => b.eval p.secParam,
    ((ComputableInPolyTime.unary_eval b).comp hsec).polyBounded,
    fun p q _ _ x _ => hb p.secParam q x.1⟩

end Cslib.Crypto.Protocols.UC.Quantum.Computational.Global
