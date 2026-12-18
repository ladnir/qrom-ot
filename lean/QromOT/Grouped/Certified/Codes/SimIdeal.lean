import QromOT.Grouped.Certified.Codes.SimWrites
import QromOT.Grouped.Certified.Codes.WireReal

/-! # W2b: raw and routed presentations of the four-way ideal network

`Sim.Back (shape k) = OTBackdoor ⊕ Writes (shape k).Value` and
`Sim.Reply = OTBackdoorReply ⊕ Bool`. The backdoor half reuses the binary fixed-width
codes (`CertifiedNetworkIdeal.backdoorPort`); the programming half is the framed writes
port of `SimWrites`, parametrized by an entry code
`entry k : (Σ x : (shape k).Address, (shape k).Value x) ↪ List Bool`, which the
setup-port owner fixes (it should be the setup port's own entry code).
The lending `Sim.BackL` is empty on both halves (`ProgrammingWrapper.controlLend` with an
empty backdoor lending), so the card is `0`.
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
open CertifiedNetworkCodecs CertifiedNetworkPorts CertifiedPartyUniform CertifiedNetworkIdeal

/-- An entry of a programming batch at parameter `k`. -/
abbrev Entry (k : ℕ) := Σ x : (shape k).Address, (shape k).Value x

instance entryFinite (k : ℕ) : Finite (Entry k) := inferInstance

variable (entry : ∀ k, Entry k ↪ List Bool)

/-- The ideal network word port at parameter `k`. -/
abbrev idealWord (k : ℕ) : WordPort (Sim.Back (shape k)) Sim.Reply :=
  backdoorPort.sum (writesPort (entry k))

/-- Raw ideal network presentation (for `FourWay.rawIdeal`). -/
def rawIdeal : RawPort Certified.idealNetwork :=
  ⟨DepWordInterface.net (idealWord entry), fun _ _ => 0,
    fun _ q => by cases q <;> exact (show Empty ≃ Fin 0 from Equiv.equivOfIsEmpty _ _)⟩

/-- Routed ideal network words (for `FourWay.routedIdeal`). -/
def routedIdeal : DepWordInterface (fun k => netSpec
    (RoutedNetQ 2 (BatchInput (batch k)) (Sim.Back (shape k)))
    (RoutedNetR (OTOutput (batch k).Output) Sim.Reply)) :=
  DepWordInterface.net (fun k => (partyWord k).sum (idealWord entry k))

theorem rawIdeal_words : (rawIdeal entry).words = DepWordInterface.net (idealWord entry) := rfl

theorem rawIdeal_card : HasLendCard 2 (rawIdeal entry).words (rawIdeal entry).card := const 0

/-! ## Reply lengths -/

theorem backdoorReply_width : backdoorReply.width = 5 := by
  simp [backdoorReply, option_width, status, BitCode.prod_width]

theorem rawIdeal_reply_le (k : ℕ) (q) (r) : ((rawIdeal entry).words.reply k q r).length ≤ 6 := by
  rcases r with rb | rw
  · change (List.ofFn (backdoorReply.enc rb)).length + 1 ≤ _
    rw [List.length_ofFn, backdoorReply_width]
  · change (List.ofFn (BitCode.bool.enc rw)).length + 1 ≤ _
    rw [List.length_ofFn]
    simp only [BitCode.bool_width]
    omega

theorem rawIdeal_reply_le_cap (k : ℕ) (q) (r) :
    ((rawIdeal entry).words.reply k q r).length ≤ replyCap k :=
  (rawIdeal_reply_le entry k q r).trans (by unfold replyCap; omega)

theorem routedIdeal_reply_le (k : ℕ) (q) (r) :
    ((routedIdeal entry).reply k q r).length ≤ replyCap k := by
  rcases r with rp | (rb | rw)
  · change (List.ofFn ((partyReply (batch k) (fields k)).enc rp)).length + 1 ≤ _
    rw [List.length_ofFn, partyReply_width']
    unfold replyCap
    omega
  · change (List.ofFn (backdoorReply.enc rb)).length + 1 + 1 ≤ _
    rw [List.length_ofFn, backdoorReply_width]
    unfold replyCap
    omega
  · change (List.ofFn (BitCode.bool.enc rw)).length + 1 + 1 ≤ _
    rw [List.length_ofFn]
    unfold replyCap
    simp only [BitCode.bool_width]
    omega

end QromOT.BatchOT.Grouped.Lattice.FourWay.Wire
