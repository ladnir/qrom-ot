import QromOT.Grouped.Certified.Sender.BootProofAux.Patch
import QromOT.Grouped.Certified.Sender.Final

/-! # X4b′: the boot word fact, and the sender machine without hypotheses

`bootWord : BootWord Sid`: the state word of the boot, `fun (k, w) => stateEnc Sid k (bootFrom Sid k w)`,
is uniform polynomial time. The machine (`bootFn`) reads the tape part, the format, the slots,
the modulus words and the challenge word from `w`; it tests the tape part (`tapeOK`) and outputs
either the default state word or, selected by the slot word (`slotSel`), the word assembled from
the normalized stored banks (`Banks`), the boot patch entry words (`Patch`), the empty cache and the
memory word (`Memory`). `bootFn_eq`: it is the state word of the boot.

`sender_machine_final`: the `FourWay.sender_machine` obligation (`Sender/Main.lean`), with the obligation's
binders and no hypothesis (`sender_machine_closed bootWord`).
-/
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1600000
set_option synthInstance.maxSize 4096
namespace QromOT.BatchOT.Grouped.Lattice.Certified.SenderBoot
open Cslib Cslib.Crypto.Protocols.UC.Quantum
open Turing.MultiTapeTM ComputableInPolyTime
open QromOT.BatchOTq QromOT.BatchOT.Grouped.Shape QromOT.BatchOT.Grouped.Lattice.FourWay
open QromOT.BatchOT.Grouped.Lattice.Certified.Seeded
open QromOT.BatchOT.Global.CertifiedNetworkPorts (word readWord readWord_word)
open Cslib.Encoding (encProd encBits undelimit dropDelimited)
open SenderMachine (Slots slotCode readSome tapePart contextPart samplePart auxPart defaultState)
open SenderCert (BootWord bootFrom bootFrom_of modState modBanks modsFrom formatOf slotsFrom sidePart
  staticDataEnc stateEnc)
open Gate (normBanks)
open FS.Growing

/-! ### Selection by the slot word -/

theorem readWord_of_ne {X : Type} (c : BitCode X) (d : X) {sw : List Bool}
    (h : ∀ x, word c x ≠ sw) : readWord c d sw = d := by
  unfold readWord
  split_ifs with hw
  · cases hd : c.dec (fun i => sw[Fin.cast hw.symm i]) with
    | none => rfl
    | some x =>
      exfalso
      apply h x
      change List.ofFn (c.enc x) = sw
      rw [c.enc_dec _ _ hd]
      apply List.ext_getElem (by simp [hw])
      intro i _ _
      simp
  · rfl

/-- The value `G y` of the slots `y` whose word is `sw` (`G (0, ∅, 0)` if there is none). -/
def slotSel {β : Type} (sw : List Bool) (G : Slots → β) : β :=
  (Finset.univ : Finset Slots).toList.foldr (fun y acc => if sw = word slotCode y then G y else acc)
    (G (0, ∅, 0))

theorem foldr_sel_word {β : Type} (G : Slots → β) (y : Slots) :
    ∀ l : List Slots, y ∈ l →
      l.foldr (fun y' acc => if word slotCode y = word slotCode y' then G y' else acc) (G (0, ∅, 0)) = G y
  | [], h => absurd h List.not_mem_nil
  | y' :: l, h => by
    rw [List.foldr_cons]
    by_cases hy : y = y'
    · rw [if_pos (congrArg _ hy), hy]
    · rw [if_neg fun e => hy ((word slotCode).injective e)]
      exact foldr_sel_word G y l ((List.mem_cons.mp h).resolve_left hy)

theorem foldr_sel_none {β : Type} (G : Slots → β) {sw : List Bool} (h : ∀ y, word slotCode y ≠ sw) :
    ∀ l : List Slots,
      l.foldr (fun y acc => if sw = word slotCode y then G y else acc) (G (0, ∅, 0)) = G (0, ∅, 0)
  | [] => rfl
  | y :: l => by
    rw [List.foldr_cons, if_neg fun e => h y e.symm]
    exact foldr_sel_none G h l

theorem slotSel_eq {β : Type} (sw : List Bool) (G : Slots → β) :
    slotSel sw G = G (readWord slotCode (0, ∅, 0) sw) := by
  by_cases hex : ∃ y, word slotCode y = sw
  · obtain ⟨y, rfl⟩ := hex
    rw [readWord_word]
    exact foldr_sel_word G y _ (Finset.mem_toList.mpr (Finset.mem_univ _))
  · push_neg at hex
    rw [readWord_of_ne _ _ hex]
    exact foldr_sel_none G hex _

theorem slotSel_ppt {X β : Type} {e : X ↪ List Bool} {encB : β ↪ List Bool} {sw : X → List Bool}
    {G : X → Slots → β} (hs : ComputableInPolyTime sw e encBits)
    (hG : ∀ y, ComputableInPolyTime (fun x => G x y) e encB) :
    ComputableInPolyTime (fun x => slotSel (sw x) (G x)) e encB := by
  have key : ∀ l : List Slots, ComputableInPolyTime (fun x =>
      l.foldr (fun y acc => if sw x = word slotCode y then G x y else acc) (G x (0, ∅, 0))) e encB := by
    intro l
    induction l with
    | nil => exact hG _
    | cons y l ih => exact ite_decide (decide_eq' hs (const _)) (hG y) ih
  exact key _

/-! ### The boot machine -/

variable (Sid : Type) [Global.Session Sid]

/-- The slot word of an input word. -/
def slotWordOf (w : List Bool) : List Bool := undelimit (dropDelimited (sidePart w))

/-- The challenge word of an input word. -/
def cwOf (k : ℕ) (w : List Bool) : List Bool :=
  assembleWord (k, encProd encBits encBits (contextPart w, samplePart w))

/-- **The state word at the slots `y`** on a valid tape. -/
def goodW (y : Slots) (x : ℕ × List Bool) : List Bool :=
  encProd staticDataEnc (encProd encBits encBits)
    (((normBanks Sid x.1 (rawLocal x.1 (formatOf x.2) (modsFrom x.2) (tapePart x.2),
        rawForeign Sid x.1 (formatOf x.2) (modsFrom x.2) (tapePart x.2))).1,
      (normBanks Sid x.1 (rawLocal x.1 (formatOf x.2) (modsFrom x.2) (tapePart x.2),
        rawForeign Sid x.1 (formatOf x.2) (modsFrom x.2) (tapePart x.2))).2,
      patchW Sid x.1 (formatOf x.2) (tapePart x.2) (cwOf x.1 x.2) y.1 y.2.1 y.2.2),
     ([] : List Bool), memW Sid x.1 (formatOf x.2) (tapePart x.2) y.1)

/-- **The boot machine.** -/
def bootFn (x : ℕ × List Bool) : List Bool :=
  if tapeOK Sid x.1 (formatOf x.2) (tapePart x.2) = true then
    slotSel (slotWordOf x.2) fun y => goodW Sid y x
  else stateEnc Sid x.1 (defaultState x.1)

variable {Sid}

/-- **The boot machine computes the state word of the boot.** -/
theorem bootFn_eq (x : ℕ × List Bool) : bootFn Sid x = stateEnc Sid x.1 (bootFrom Sid x.1 x.2) := by
  obtain ⟨k, W⟩ := x
  unfold bootFn
  dsimp only
  cases hr : readSome (tapeCode Sid k (formatOf W)) (tapePart W) with
  | none =>
    have hf : tapeOK Sid k (formatOf W) (tapePart W) = false := by
      cases h : tapeOK Sid k (formatOf W) (tapePart W)
      · rfl
      · obtain ⟨t, ht⟩ := tapeOK_iff.mp h
        rw [hr] at ht
        cases ht
    rw [if_neg (by rw [hf]; decide)]
    unfold bootFrom
    rw [hr]
  | some t =>
    have ht := readSome_tape hr
    rw [if_pos (tapeOK_iff.mpr ⟨t, hr⟩), slotSel_eq, bootFrom_of rfl hr]
    change goodW Sid (slotsFrom W) (k, W) = _
    unfold goodW
    dsimp only
    rw [← ht, ← modBanks_words, patchW_tape, memW_tape]
    rfl

/-! ### Polynomial time -/

theorem defaultWord_ppt :
    ComputableInPolyTime (fun k => stateEnc Sid k (defaultState k)) encUnary encBits := by
  have hB := Gate.defaultBanks_ppt Sid
  exact ((hB.fst'.prod (hB.snd'.prod (const (encOut := encList encBits) ([] : List (List Bool))))).prod
    ((const (encOut := encBits) ([] : List Bool)).prod memoryCodeX2.dflt_ppt)).of_enc_eq fun _ => rfl

theorem bootFn_ppt : ComputableInPolyTime (bootFn Sid) (encProd encUnary encBits) encBits := by
  have hk := fst encUnary encBits
  have hW := snd encUnary encBits
  have hu := ComputableInPolyTime.undelimit.comp hW
  have htw : ComputableInPolyTime (fun x : ℕ × List Bool => tapePart x.2) _ encBits :=
    ComputableInPolyTime.undelimit.comp hu
  have hside : ComputableInPolyTime (fun x : ℕ × List Bool => sidePart x.2) _ encBits :=
    ComputableInPolyTime.dropDelimited.comp (ComputableInPolyTime.dropDelimited.comp
      (ComputableInPolyTime.dropDelimited.comp hu))
  have hQ : ComputableInPolyTime (fun x : ℕ × List Bool => formatOf x.2) _ encUnary :=
    length_bits_comp (ComputableInPolyTime.undelimit.comp hside)
  have hmods : ComputableInPolyTime (fun x : ℕ × List Bool => modsFrom x.2) _ (encList encBits) :=
    computableInPolyTime_frames.comp (ComputableInPolyTime.dropDelimited.comp
      (ComputableInPolyTime.dropDelimited.comp hside))
  have hctx : ComputableInPolyTime (fun x : ℕ × List Bool => contextPart x.2) _ encBits :=
    ComputableInPolyTime.undelimit.comp (ComputableInPolyTime.dropDelimited.comp hu)
  have hsmp : ComputableInPolyTime (fun x : ℕ × List Bool => samplePart x.2) _ encBits :=
    ComputableInPolyTime.dropDelimited.comp hW
  have hpair : ComputableInPolyTime
      (fun x : ℕ × List Bool => encProd encBits encBits (contextPart x.2, samplePart x.2)) _ encBits :=
    (hctx.prod hsmp).of_enc_eq fun _ => rfl
  have hcw : ComputableInPolyTime (fun x : ℕ × List Bool => cwOf x.1 x.2) _ encBits :=
    assembleWord_ppt.comp (hk.prod hpair)
  have hsw : ComputableInPolyTime (fun x : ℕ × List Bool => slotWordOf x.2) _ encBits :=
    ComputableInPolyTime.undelimit.comp (ComputableInPolyTime.dropDelimited.comp hside)
  have hbanks := rawBanks_ppt (Sid := Sid) hk hQ hmods htw
  have hgood : ∀ y : Slots, ComputableInPolyTime (goodW Sid y) (encProd encUnary encBits) encBits := by
    intro y
    have hp := patchW_ppt (Sid := Sid) hk hQ htw hcw y.1 y.2.1 y.2.2
    have hm := memW_ppt (Sid := Sid) hk hQ htw y.1
    exact ((hbanks.fst'.prod (hbanks.snd'.prod hp)).prod
      ((const (encOut := encBits) ([] : List Bool)).prod hm)).of_enc_eq fun _ => rfl
  have hok : ComputableInPolyTime
      (fun x : ℕ × List Bool => decide (tapeOK Sid x.1 (formatOf x.2) (tapePart x.2) = true)) _ encBool :=
    (tapeOK_ppt (Sid := Sid) hk hQ htw).of_enc_eq fun x => by
      cases tapeOK Sid x.1 (formatOf x.2) (tapePart x.2) <;> rfl
  exact ite_decide hok (slotSel_ppt hsw fun y => hgood y) (defaultWord_ppt.comp hk)

variable (Sid) in
/-- **X4b′: the boot word fact.** -/
theorem bootWord : BootWord Sid :=
  (bootFn_ppt (Sid := Sid)).of_enc_eq fun x => by rw [bootFn_eq]

end QromOT.BatchOT.Grouped.Lattice.Certified.SenderBoot

namespace QromOT.BatchOT.Grouped.Lattice.FourWay
open Cslib Cslib.Quantum Cslib.Crypto Cslib.Crypto.Protocols.UC Cslib.Crypto.Protocols.UC.Quantum
open Cslib.Crypto.Protocols.UC.Quantum.Computational
open QromOT.BatchOTq QromOT.BatchOT.Grouped.Shape QromOT.BatchOT.Grouped.Shape.Encoding
open FS.Growing FS.Growing.Regev Certified
open scoped Classical

variable {Sid : Type} [Global.Session Sid] [DecidableEq Sid] (sid : Sid)
variable {AQ AR : ℕ → Type} {LA : (k : ℕ) → ℕ → AQ k → Type}
  (external : Presentation (fun k => LA k k) (fun k => netSpec (AQ k) (AR k)))

/-- **X4m2, closed**: the gate-form sender machine for every adversary, tester, auxiliary word,
column, hybrid set and row context of the leaf (the binders of the `sender_machine` obligation). -/
theorem sender_machine_final {cap : ℕ → ℕ} (hcap : PolynomiallyBounded cap)
    (control : ∀ k q r, (external.words.reply k q r).length ≤ cap k)
    (A : Computational.Global.Adversary (deployment encoding sid setupPort)
      (boundary (LA := LA) external partyPort) realNetwork)
    (hA : (source encoding sid setupPort (LA := LA) external partyPort rawReal routedReal).Eligible A)
    (Z : Computational.Global.Tester (deployment encoding sid setupPort)
      (boundary (LA := LA) external partyPort) {0})
    (hZ : (source encoding sid setupPort (LA := LA) external partyPort rawReal routedReal).Tests
      A {0} Z)
    (z : ℕ → List Bool) (hz : PolynomiallyBounded fun k => (z k).length)
    (a : ∀ k, (shape k).A) (B : ∀ k, Finset (shape k).A) (c : ∀ k, Context k) :
    SenderGateMachine sid external A Z z a B c :=
  sender_machine_closed sid external (SenderBoot.bootWord Sid) hcap control A hA Z hZ z hz a B c

end QromOT.BatchOT.Grouped.Lattice.FourWay
