import QromOT.Grouped.Certified.Sender.CertificateAux.Words
import QromOT.Grouped.Certified.Reduction.TableWordsAux.Pair

/-! # X4b′: the word facts of the sender certificate after the moduli fix

After audit 4's fix (b) (R-S) the state word no longer derives the moduli from `k`: the stored
banks `loc`, `for` are plain words, and `bootFrom` copies the moduli from the side word
(`trueMods`, the 24 true modulus words, `Sender/CertificateAux/Boot.lean`). The old obstruction
(`stateEnc_modulus`, `boot_modulus`: every uniform family of state words computes the least
irreducible moduli) is gone and its statements are deleted; X4w's `static_modulus`
(`Reduction/TableWords.lean`, honest slot) is kept.

`SenderWords Sid` now has two fields:

* `pair`, proved: `entryPair_words` (`Reduction/TableWordsAux/Pair.lean`);
* `boot`, the statement `BootWord Sid` below: `fun (k, w) => stateEnc Sid k (bootFrom Sid k w)` in
  uniform polynomial time, proved by X4b′ (`bootWord`, `Sender/BootProof.lean`). On a word whose
  tape part decodes at the format read from the side word it is `stateEnc` of
  `modState (modsFrom w) t b A a ch`, so the proof needs, in uniform polynomial time from `(k, w)`:
  - the fixed-width tape split and its validity (`readSome (tapeCode Sid k (formatOf w))`),
  - the coefficient words of both seeds, with the side moduli (`withMods`), then `normBanks`
    (`normBanks_ppt` is proved),
  - the slots (`slotsFrom`) and the challenge `challengeOf k ∘ assembleWord`,
  - the boot patch `tapePatch (rowList k) (indexList k) t b A a ch` as `setupEntry` words, which
    includes the public keys `Switch.columns` of the hybrid columns from the tape coins,
  - the memory word `word (memoryCodeX2.code k) (t.memory b)` (`restored` from the first packet
    and the masks).

`SenderWords.of_boot` assembles the word facts from `BootWord`.
-/
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1600000
set_option synthInstance.maxSize 4096
namespace QromOT.BatchOT.Grouped.Lattice.Certified.SenderCert
open Cslib Cslib.Crypto.Protocols.UC.Quantum
open QromOT.BatchOTq QromOT.BatchOT.Grouped.Shape
open QromOT.BatchOT.Grouped.Lattice.FourWay QromOT.BatchOT.Grouped.Lattice.Certified.Seeded
open Turing.MultiTapeTM ComputableInPolyTime
open Cslib.Encoding (encProd encBits undelimit undelimit_delimit_append)
open FS.Growing SenderMachine

variable (Sid : Type) [Global.Session Sid]

/-- **The boot word fact** (X4b′, open): the boot followed by the state code is uniform
polynomial time. -/
def BootWord : Prop :=
  ComputableInPolyTime (fun x : ℕ × List Bool => stateEnc Sid x.1 (bootFrom Sid x.1 x.2))
    (encProd encUnary encBits) encBits

variable {Sid}

/-- **The word facts from the boot word fact**: `pair` is `entryPair_words`. -/
theorem SenderWords.of_boot (h : BootWord Sid) : SenderWords Sid :=
  ⟨entryPair_words, h⟩

/-- The static word is the first frame of the state word. -/
theorem undelimit_stateEnc (k : ℕ) (st : SenderState Sid k) :
    undelimit (stateEnc Sid k st) = staticEnc Sid k (toStatic st) := by
  rw [stateEnc_apply, wordsEnc, Cslib.Encoding.encProd_apply, encBits_apply,
    undelimit_delimit_append]
  rfl

end QromOT.BatchOT.Grouped.Lattice.Certified.SenderCert
