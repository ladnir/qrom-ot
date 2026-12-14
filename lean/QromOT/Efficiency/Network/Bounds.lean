import QromOT.Efficiency.Network.Ideal

/-! # Reply bounds after authenticated caller absorption -/

noncomputable section
set_option backward.isDefEq.respectTransparency false
namespace QromOT.BatchOT.Global.CertifiedNetworkBounds

open Cslib Cslib.Crypto.Protocols.UC Cslib.Crypto.Protocols.UC.Quantum
open Cslib.Crypto.Protocols.UC.Quantum.Computational
open Cslib.Crypto.Protocols.UC.GlobalPort (Stamped)
open Cslib.Crypto.Protocols.UC.ProgrammableRO (Position)
open Turing.MultiTapeTM DepWordInterface
open QromOT.BatchOT QromOT.BatchOTq AuthenticatedLayout
open CertifiedNetworkCodecs CertifiedNetworkPorts

variable (F : ℕ → Params) (D : ∀ k, Fields (F k))
variable {Sid : Type} [Session Sid]

/-- The actual residual interface of the absorbed program. The original
adversary/environment control port is internal to the absorbed program. -/
def jointWords {N : Network} (port : DepWordInterface (fun k =>
    netSpec (RoutedNetQ 2 (BatchInput (F k)) (N.query k))
      (RoutedNetR (OTOutput (F k).Output) (N.reply k)))) (target : Sid) :
    DepWordInterface (fun k => execSpec 2 (BatchInput (F k)) (OTOutput (F k).Output)
      (RoutedNetQ 2 (BatchInput (F k)) (N.query k)) (RoutedNetR (OTOutput (F k).Output) (N.reply k))
      ⊕ₒ Stamped (Position Sid 2) (SetupR (F k))) :=
  ((partyWords F D).sum port).sum (CertifiedSetupWords.words F target)

def realRoutedWords :=
  DepWordInterface.net (fun k => (partyPort F D k).sum (realWordPort F D k))

def idealRoutedWords (target : Sid) :=
  DepWordInterface.net (fun k => (partyPort F D k).sum (CertifiedNetworkIdeal.idealPort (F k) target))

abbrev realJoint (target : Sid) := jointWords (N := realNetwork F) F D (realRoutedWords F D) target
abbrev idealJoint (target : Sid) :=
  jointWords (N := CertifiedNetworkIdeal.idealNetwork F) F D (idealRoutedWords F D target) target


/-- Preserve the lending order of the absorbed setup and routed endpoint. -/
def jointPresentation {N : Network} (target : Sid) (net : RawPort N)
    (routed : DepWordInterface (fun k => netSpec
      (RoutedNetQ 2 (BatchInput (F k)) (N.query k))
      (RoutedNetR (OTOutput (F k).Output) (N.reply k)))) :
    Presentation (fun k => Sum.elim
      (Sum.elim (fun _ : Fin 2 × BatchInput (F k) => Empty)
        (Sum.elim (fun _ : Fin 2 × BatchInput (F k) => Empty) (N.lend k k)))
      (Stamped (Position Sid 2) (SetupL (F k) Sid k)))
      (fun k => execSpec 2 (BatchInput (F k)) (OTOutput (F k).Output)
        (RoutedNetQ 2 (BatchInput (F k)) (N.query k)) (RoutedNetR (OTOutput (F k).Output) (N.reply k))
        ⊕ₒ Stamped (Position Sid 2) (SetupR (F k))) where
  words := jointWords F D routed target
  card k := Sum.elim (Sum.elim (fun _ => 0) (Sum.elim (fun _ => 0) (net.card k)))
    ((CertifiedSetupWords.presentation F target).card k)
  lend := lendSum (lendSum (fun _ _ => (Equiv.equivOfIsEmpty Empty (Fin 0)))
    (lendSum (fun _ _ => (Equiv.equivOfIsEmpty Empty (Fin 0))) net.lend))
      (CertifiedSetupWords.presentation F target).lend

abbrev realPresentation (target : Sid) :=
  jointPresentation F D target (realPort F D) (realRoutedWords F D)

abbrev idealPresentation (target : Sid) :=
  jointPresentation F D target (CertifiedNetworkIdeal.idealRaw F target) (idealRoutedWords F D target)

def replyCap (k : ℕ) : ℕ :=
  8 + (F k).n * (D k).message.width + flightWidths (F k) (D k)

theorem replyCap_poly (hn : PolynomiallyBounded (fun k => (F k).n))
    (hm : PolynomiallyBounded (fun k => (D k).message.width))
    (hf : PolynomiallyBounded (fun k => flightWidths (F k) (D k))) :
    PolynomiallyBounded (replyCap F D) :=
  ((PolynomiallyBounded.const 8).add (hn.mul hm)).add hf

omit [Session Sid] in
private theorem setup_length {P : Params} (q : CertifiedSetupWords.Query P Sid) (r) :
    (CertifiedSetupWords.reply q r).length ≤ 1 := by
  rcases q with ⟨_,_ | _⟩ <;> cases r
  · exact Nat.zero_le _
  · exact Nat.le_refl _
  · exact Nat.le_refl _

theorem realReplyBound (target : Sid) (k : ℕ) (q) (r) :
    ((realJoint F D target).reply k q r).length ≤ replyCap F D k := by
  have hw := realReply_width_le (F k) (D k)
  rcases q with (p | g) | o
  · change (List.ofFn ((partyReply (F k) (D k)).enc r)).length ≤ _
    rw [List.length_ofFn, partyReply_width]
    unfold replyCap
    omega
  · rcases r with rp | rn
    · change (encSum (word (partyReply (F k) (D k))) _ (.inl rp)).length ≤ _
      change (List.ofFn ((partyReply (F k) (D k)).enc rp)).length + 1 ≤ _
      rw [List.length_ofFn, partyReply_width]
      unfold replyCap
      omega
    · change (List.ofFn ((realReply (F k) (D k)).enc rn)).length + 1 ≤ _
      rw [List.length_ofFn]
      unfold replyCap
      omega
  · have h := setup_length o r
    change (CertifiedSetupWords.reply o r).length ≤ _
    unfold replyCap
    omega

theorem idealReplyBound (target : Sid) (k : ℕ) (q) (r) :
    ((idealJoint F D target).reply k q r).length ≤ replyCap F D k := by
  rcases q with (p | g) | o
  · change (List.ofFn ((partyReply (F k) (D k)).enc r)).length ≤ _
    rw [List.length_ofFn, partyReply_width]
    unfold replyCap
    omega
  · rcases r with rp | (rb | rw)
    · change (List.ofFn ((partyReply (F k) (D k)).enc rp)).length + 1 ≤ _
      rw [List.length_ofFn, partyReply_width]
      unfold replyCap
      omega
    · change (List.ofFn (CertifiedNetworkIdeal.backdoorReply.enc rb)).length + 1 + 1 ≤ _
      rw [List.length_ofFn]
      have h : CertifiedNetworkIdeal.backdoorReply.width = 5 := by
        simp [CertifiedNetworkIdeal.backdoorReply, option_width, CertifiedNetworkIdeal.status, BitCode.prod_width]
      rw [h]
      unfold replyCap
      omega
    · change (List.ofFn (BitCode.bool.enc rw)).length + 1 + 1 ≤ _
      rw [List.length_ofFn]
      unfold replyCap
      simp only [BitCode.bool_width]
      omega
  · have h := setup_length o r
    change (CertifiedSetupWords.reply o r).length ≤ _
    unfold replyCap
    omega

end QromOT.BatchOT.Global.CertifiedNetworkBounds
