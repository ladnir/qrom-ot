import QromOT.Grouped.Certified.Codes.WireMessage
import QromOT.Grouped.Certified.Codes.WireParty

/-! # W2b: raw and routed presentations of the four-way real network

`rawReal` presents `realNetwork` (`(shape k).Schedule` / `Option (shape k).Message`, no
lending) with the fixed-width codes of `WireMessage`; invalid words decode to the
default request `.read 0` and the default reply `none`. `routedReal` is the binary
layout: one word channel carrying the sum of the party port and the network port.
-/
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1600000
set_option synthInstance.maxSize 4096
namespace QromOT.BatchOT.Grouped.Lattice.FourWay.Wire
open Cslib Cslib.Crypto.Protocols.UC Cslib.Crypto.Protocols.UC.Quantum
open Cslib.Crypto.Protocols.UC.Quantum.Computational
open Turing.MultiTapeTM ComputableInPolyTime
open QromOT.BatchOTq QromOT.BatchOT.Grouped.Shape FS.Growing
open QromOT.BatchOT.Global
open CertifiedNetworkCodecs CertifiedNetworkPorts CertifiedPartyUniform

/-- The real network word port at parameter `k`. -/
abbrev realWord (k : ℕ) : WordPort (shape k).Schedule (Option (shape k).Message) :=
  port (schedule k) (realReply k) (.read 0) none

/-- Raw real network presentation (for `FourWay.rawReal`). -/
def rawReal : RawPort Certified.realNetwork :=
  ⟨DepWordInterface.net realWord, fun _ _ => 0,
    fun _ _ => (show Empty ≃ Fin 0 from Equiv.equivOfIsEmpty _ _)⟩

/-- Routed real network words (for `FourWay.routedReal`). -/
def routedReal : DepWordInterface (fun k => netSpec
    (RoutedNetQ 2 (BatchInput (batch k)) (shape k).Schedule)
    (RoutedNetR (OTOutput (batch k).Output) (Option (shape k).Message))) :=
  DepWordInterface.net (fun k => (partyWord k).sum (realWord k))

theorem rawReal_words : rawReal.words = DepWordInterface.net realWord := rfl

theorem rawReal_card : HasLendCard 2 rawReal.words rawReal.card := const 0

set_option maxHeartbeats 1000000 in
theorem rawReal_norm : rawReal.words.UniformNormalization := by
  have forget : ComputableInPolyTime (fun x : ℕ × (Unit × List Bool) => (x.1, x.2.2))
      (DepWordInterface.normInput Unit) encSizedWord :=
    (fst _ _).prod ((snd _ _).comp (snd _ _))
  have hq := normalize_ppt schedule (fun _ => .read 0) valid_schedule default_schedule_ppt
  have hr := normalize_ppt realReply (fun _ => none) valid_realReply default_realReply_ppt
  refine ⟨?_, ?_⟩
  · change ComputableInPolyTime
      (fun x : ℕ × (Unit × List Bool) =>
        word (schedule x.1) (readWord (schedule x.1) (.read 0) x.2.2))
      (DepWordInterface.normInput Unit) encBits
    have h := hq.comp forget
    simpa only [Function.comp_def] using h
  · change ComputableInPolyTime
      (fun x : ℕ × (Unit × List Bool) =>
        word (realReply x.1) (readWord (realReply x.1) none x.2.2))
      (DepWordInterface.normInput Unit) encBits
    have h := hr.comp forget
    simpa only [Function.comp_def] using h

/-! ## Reply lengths -/

/-- One polynomial cap on party, raw network and routed network replies. -/
def replyCap (k : ℕ) : ℕ := 8 + n k * n k + messageWidths k

theorem replyCap_ppt : ComputableInPolyTime replyCap encUnary encUnary :=
  unary_add' (unary_add' (const 8) (unary_mul' n_ppt n_ppt)) width_messageWidths

theorem replyCap_poly : PolynomiallyBounded replyCap := replyCap_ppt.polynomiallyBounded

theorem party_reply_le (k : ℕ) (q) (r) : (party.words.reply k q r).length ≤ replyCap k := by
  rw [party_reply_length]
  unfold replyCap
  omega

theorem rawReal_reply_le (k : ℕ) (q) (r) : (rawReal.words.reply k q r).length ≤ replyCap k := by
  change (List.ofFn ((realReply k).enc r)).length ≤ _
  rw [List.length_ofFn]
  have := realReply_width_le k
  unfold replyCap
  omega

theorem routedReal_reply_le (k : ℕ) (q) (r) : (routedReal.reply k q r).length ≤ replyCap k := by
  rcases r with rp | rn
  · change (encSum (word (partyReply (batch k) (fields k))) _ (.inl rp)).length ≤ _
    change (List.ofFn ((partyReply (batch k) (fields k)).enc rp)).length + 1 ≤ _
    rw [List.length_ofFn, partyReply_width']
    unfold replyCap
    omega
  · change (List.ofFn ((realReply k).enc rn)).length + 1 ≤ _
    rw [List.length_ofFn]
    have := realReply_width_le k
    unfold replyCap
    omega

end QromOT.BatchOT.Grouped.Lattice.FourWay.Wire
