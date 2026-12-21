import QromOT.Global.Authenticated.AbsorbScope
import CslibFrontier.Crypto.Protocols.UC.Quantum.GlobalSetup.PassRight
import CslibFrontier.Crypto.Protocols.UC.Quantum.ComputationalGlobal
import CslibFrontier.Crypto.Protocols.UC.Quantum.QPT.DependentComp

/-! # Strict global simulator attachment by bounded-state composition -/

noncomputable section
set_option backward.isDefEq.respectTransparency false
namespace QromOT.BatchOT.Global.CertifiedGlobalComp

open Cslib Cslib.Crypto.Protocols.UC Cslib.Crypto.Protocols.UC.Quantum
open Cslib.Crypto.Protocols.UC.Quantum.Computational
open Turing.MultiTapeTM DepWordInterface
open scoped Cslib.OracleSpec

variable {n : ℕ} {d : Computational.Global.Deployment n}
  {B : Boundary n} {N M : Network}
  (A : Computational.Global.Adversary d B N)
  (S : ∀ k, Quantum.GlobalPort.ScopedAdv n (d.held k) (d.owner k)
    (B.input k) (B.output k) (M.query k) (M.reply k)
    (RoutedNetQ n (B.input k) (N.query k)) (RoutedNetR (B.output k) (N.reply k))
    (d.lend k) (d.reply k) (B.partyLend k) (M.lend k)
    (fun j => Sum.elim (B.partyLend k j) (N.lend k j)))

/-- Attach the actual scoped simulator. The only polynomial width constraint
on the shared setup is the middle reply cap. Requests are forwarded intact. -/
def certificate
    (raw : RoutedPort B N) (ideal : RoutedPort B M)
    (a : DepQPTCertificate (fun k C => (Quantum.GlobalPort.routeAccess (A k)) k C)
      (raw.words.sum d.port.words) B.control.words (lendSum raw.lend d.port.lend) B.control.lend)
    (s : DepQPTCertificate (fun k C => (Quantum.GlobalPort.routeAccess (S k)) k C)
      (ideal.words.sum d.port.words) raw.words (lendSum ideal.lend d.port.lend) raw.lend)
    (norm : d.port.words.UniformNormalization)
    (cardCost : ComputableInPolyTime
      (fun x : PPTParam n × (d.port.words.Channel × List Bool) =>
        d.port.card x.1.secParam (d.port.words.decodeQuery x.1.secParam x.2.1 x.2.2))
      (encProd (encPPTParam n) (encProd (encFinite d.port.words.Channel) encBits)) encUnary)
    (cap : Polynomial ℕ)
    (fits : ∀ k q r, ((raw.words.sum d.port.words).reply k q r).length ≤ cap.eval k)
    (size : PPTParam n → ℕ)
    (hsize : PolyBounded (fun p => (encPPTParam n p).length) size)
    (bounded : ∀ (p : PPTParam n) (st : ((Quantum.GlobalPort.routeAccess (S p.secParam)) p.secParam p.corrupted).State),
      ((s.codec p.secParam p.corrupted).enc st).length ≤ size p) :
    DepQPTCertificate
      (fun k C => (Quantum.GlobalPort.routeAccess (AuthenticatedAbsorb.compSim (A k) (S k))) k C)
      (ideal.words.sum d.port.words) B.control.words (lendSum ideal.lend d.port.lend) B.control.lend := by
  have he :
      (fun k C => (Quantum.GlobalPort.routeAccess (AuthenticatedAbsorb.compSim (A k) (S k))) k C) =
        (fun k C => ((Quantum.GlobalPort.routeAccess (A k)) k C).comp
          (QMachine.passRight ((Quantum.GlobalPort.routeAccess (S k)) k C))) :=
    funext fun k => funext fun C => Quantum.GlobalPort.routeAccess_compSim (A k) (S k) k C
  rw [he]
  refine a.compOfBoundedState (s.passRight norm cardCost)
    ?_ size hsize (fun p _ _ _ out _ => (bounded p out.2).trans (le_max_left _ _))
  have hs : ComputableInPolyTime (fun p : PPTParam n => p.secParam) (encPPTParam n) encUnary := by
    fun_prop
  exact ⟨fun p => cap.eval p.secParam, ((ComputableInPolyTime.unary_eval cap).comp hs).polyBounded,
    fun p q _ _ x _ => fits p.secParam q x.1⟩

end QromOT.BatchOT.Global.CertifiedGlobalComp
