import QromOT.Efficiency.Sampling.HonestMixture
import QromOT.Efficiency.Sampling.Certificate

/-! # Both reduction tests from the encoded controllers -/

noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2400000
namespace QromOT.BatchOT.Global.CertifiedProfile

open Cslib Cslib.Quantum Cslib.Crypto Cslib.Crypto.Protocols.UC Cslib.Crypto.Protocols.UC.Quantum
open Cslib.Crypto.Protocols.UC.Quantum.Computational
open QromOT.BatchOTq AuthenticatedLayout CertifiedNetworkPorts CertifiedNetworkBounds
open QromOT.BatchOT.CertifiedHash
open CertifiedSender (KeyReplyPort Implementation)
open Turing.MultiTapeTM

variable {Sid : Type} [Session Sid] [DecidableEq Sid] {F : ℕ → Params}
  [∀ k, Nonempty (F k).Table] [∀ k, Nonempty (F k).Seed] [∀ k, Nonempty (F k).OutSeed]
  [∀ k, Nonempty (F k).RowPub] [∀ k, Nonempty {Δ : (F k).L // (F k).π Δ = 1}]
  [∀ k, Nonempty (F k).Salt] [∀ k, Nonempty (F k).Offset] [∀ k, Nonempty (F k).OutSalt]

variable (I : Instances F) (D : ∀ k, CertifiedNetworkCodecs.Fields (F k))
    (sid : Sid) {AQ AR : ℕ → Type} {LA : (k : ℕ) → ℕ → AQ k → Type}
    (external : Presentation (fun k => LA k k) (fun k => netSpec (AQ k) (AR k)))
    (A : Computational.Global.Adversary (CertifiedSetupWords.deployment F sid)
      (boundary (LA := LA) F D external) (realNetwork F))

open CertifiedFixed
open Cslib.Probability.PMF (uniformOfFintype)
variable {coords : ∀ k, Codecs (F k)} {s : ℕ} {sidCode : Sid ↪ BitString s}
  {port : KeyReplyPort F}
  {circuit : DoubleCircuit encUnary (Sid := fun _ => Sid) (s := fun _ => s) (fun _ => sidCode) coords (fun _ => sid)}

def passiveController (port : KeyReplyPort F)
    (circuit : DoubleCircuit encUnary (Sid := fun _ => Sid) (s := fun _ => s) (fun _ => sidCode) coords (fun _ => sid))
    (p : Polynomial ℕ) :=
  Controller port (realJoint F D sid) (realPresentation F D sid).lend
    (fun k => deckHonest circuit k (I.hide k) (I.enc k) (I.key k) k (p.eval k))

theorem passive_implementation
    (budget : GateBudget circuit) (a : Widths F sidCode coords)
    (fields : CertifiedNetworkWidths.PrimitiveBounds F D)
    (hn : port.UniformNormalization)
    (controllers : ∀ p, Nonempty (passiveController I D sid port circuit p))
    (Z : Computational.Global.Tester (CertifiedSetupWords.deployment F sid)
      (boundary (LA := LA) F D external) ∅) (z : ℕ → List Bool) (Q W N : ℕ → ℕ)
    (caller : Caller D sid (LA := LA) external A ∅ Z z Q W N) :
    Nonempty (Implementation port (passiveTest I D sid (LA := LA) external A coords sidCode Z
      (Q + W)) z) := by
  obtain ⟨adv,hz⟩ := caller.efficient
  obtain ⟨b,hb⟩ := (CertifiedNetworkWidths.replyCap_poly F D fields).exists_polynomial_le
  have hk := honestK_poly fields caller.publicReads caller.entries
  obtain ⟨p,hp⟩ := a.space fields hk (caller.entries.add (.const 2)) budget.work
  obtain ⟨ctrl⟩ := controllers p
  let deg := fun k => honestDegrees (F k) (fun _ => Q k + W k) k
  let T := fun k => HonestTape sidCode (coords k) (deg k) (Q k + W k)
  let ds := fun k (t : T k) => mixedBank sidCode (coords k)
    (mixedSeedTape sidCode (coords k) (deg k) (Q k + W k) t)
  let c := Controller.code ctrl ds _ (a.bank_poly hk) (fun k t =>
    mixedBank_fits _ _ _ (a.address k) (a.modulus k) (a.result k)
      (honest_degree (F k) (Q k) (W k) k))
  refine ⟨c.implementation hn hz b (fun k i r =>
    (realReplyBound F D sid k i r).trans (hb k).2) _ _ caller.aux
    (fun k => uniformOfFintype (T k)) ?_⟩
  intro k ch
  exact honest_mixture budget k (I.hide k) (I.enc k) (I.key k) (Q k + W k)
    (A k) (Z k) k (z k) ch (caller.budget k) (a.address k) (a.modulus k) (a.result k)
    (honest_degree (F k) (Q k) (W k) k) (scratch := p.eval k) (hp k)

theorem tests_of_controllers (a : Widths F sidCode coords)
    (fields : CertifiedNetworkWidths.PrimitiveBounds F D)
    (hn : port.UniformNormalization)
    (hs : ∀ p, Nonempty (senderController I D sid port circuit p))
    (hp : ∀ p, Nonempty (passiveController I D sid port circuit p)) :
    Tests I D sid (LA := LA) external A coords sidCode port := by
  obtain ⟨budget⟩ := gateBudget circuit
  exact ⟨passive_implementation I D sid external A budget a fields hn hp,
    sender_implementation I D sid external A budget a fields hn hs⟩

end QromOT.BatchOT.Global.CertifiedProfile
