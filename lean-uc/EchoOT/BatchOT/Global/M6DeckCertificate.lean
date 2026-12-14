import EchoOT.BatchOT.Global.M6DeckController
import EchoOT.BatchOT.Global.M6DeckMixture
import EchoOT.BatchOT.Global.M6TestLedger
import EchoOT.BatchOT.Global.M6Tests

/-! # One encoded input for the corrupt-sender test -/

noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2400000
namespace EchoOT.BatchOT.Global.M6Profile

open Cslib Cslib.Quantum Cslib.Crypto Cslib.Crypto.Protocols.UC Cslib.Crypto.Protocols.UC.Quantum
open Cslib.Crypto.Protocols.UC.Quantum.Computational
open EchoOT.BatchOTq AuthenticatedLayout M6NetworkPorts M6NetworkBounds
open EchoOT.BatchOT.M6Hash
open M6Sender (KeyReplyPort Implementation)
open Turing.MultiTapeTM

variable {Sid : Type} [Session Sid] [DecidableEq Sid] {F : ℕ → Params}
  [∀ k, Nonempty (F k).Table] [∀ k, Nonempty (F k).Seed] [∀ k, Nonempty (F k).OutSeed]
  [∀ k, Nonempty (F k).RowPub] [∀ k, Nonempty {Δ : (F k).L // (F k).π Δ = 1}]
  [∀ k, Nonempty (F k).Salt] [∀ k, Nonempty (F k).Offset] [∀ k, Nonempty (F k).OutSalt]

variable (I : Instances F) (D : ∀ k, M6NetworkCodecs.Fields (F k))
    (sid : Sid) {AQ AR : ℕ → Type} {LA : (k : ℕ) → ℕ → AQ k → Type}
    (external : Presentation (fun k => LA k k) (fun k => netSpec (AQ k) (AR k)))
    (A : Computational.Global.Adversary (M6SetupWords.deployment F sid)
      (boundary (LA := LA) F D external) (realNetwork F))

open M6Fixed
open Cslib.Probability.PMF (uniformOfFintype)
variable {coords : ∀ k, Codecs (F k)} {s : ℕ} {sidCode : Sid ↪ BitString s}
  {port : KeyReplyPort F}
  {circuit : DoubleCircuit encUnary (Sid := fun _ => Sid) (s := fun _ => s) (fun _ => sidCode) coords (fun _ => sid)}

def senderController (port : KeyReplyPort F)
    (circuit : DoubleCircuit encUnary (Sid := fun _ => Sid) (s := fun _ => s) (fun _ => sidCode) coords (fun _ => sid))
    (p : Polynomial ℕ) :=
  Controller port (realJoint F D sid) (realPresentation F D sid).lend
    (fun k => deckSender circuit k (I.key k) k (p.eval k))

theorem sender_implementation
    (budget : GateBudget circuit) (a : Widths F sidCode coords)
    (fields : M6NetworkWidths.PrimitiveBounds F D)
    (hn : port.UniformNormalization)
    (controllers : ∀ p, Nonempty (senderController I D sid port circuit p))
    (Z : Computational.Global.Tester (M6SetupWords.deployment F sid)
      (boundary (LA := LA) F D external) {0}) (z : ℕ → List Bool) (Q W N : ℕ → ℕ)
    (caller : Caller D sid (LA := LA) external A {0} Z z Q W N) :
    Nonempty (Implementation port (senderTest I D sid (LA := LA) external A coords sidCode Z
      (Q + W) N) z) := by
  obtain ⟨adv,hz⟩ := caller.efficient
  obtain ⟨b,hb⟩ := (M6NetworkWidths.replyCap_poly F D fields).exists_polynomial_le
  have hk := senderK_poly fields caller.publicReads caller.entries caller.activations
  obtain ⟨p,hp⟩ := a.space fields hk caller.entries budget.work
  obtain ⟨ctrl⟩ := controllers p
  let B := fun k => M6Sender.activation (F k) * (4 * (Q k + W k + N k))
  let T := fun k => SenderTape sidCode (coords k) (B k) (Q k + W k)
  let ds := fun k (t : T k) => nativeBank sidCode (coords k)
    (bankSeedTape sidCode (coords k) (senderDegrees (B k) (Q k + W k)) t)
  let c := Controller.code ctrl ds _ (a.bank_poly hk) (fun k t =>
    nativeBank_encoding_budget _ _ _ (a.address k) (a.modulus k) (a.result k)
      (sender_degree (F k) (Q k) (W k) (N k)))
  refine ⟨c.implementation hn hz b (fun k i r =>
    (realReplyBound F D sid k i r).trans (hb k).2) _ _ caller.aux
    (fun k => uniformOfFintype (T k)) ?_⟩
  intro k ch
  let ghost : FS.State (F k) :=
    (FS.protocol (F k) (I.enc k) (I.key k) k ∅).init.eval.support_nonempty.choose
  exact sender_mixture budget k (I.key k) (B k) (Q k + W k) (A k) (Z k)
    k (z k) ch ghost (caller.budget k) (a.address k) (a.modulus k) (a.result k)
    (sender_degree (F k) (Q k) (W k) (N k)) (scratch := p.eval k) (hp k)

end EchoOT.BatchOT.Global.M6Profile
