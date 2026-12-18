import QromOT.Grouped.Certified.HonestSlot.WordsAux.Net
import QromOT.Grouped.Certified.HonestSlot.WordsAux.Boot

/-! # X5w: the live step of the honest-slot machine on words

* **`honest_step_words`**: the `step` field of `HonestWords` (`StepWords Sid fake`), from the party
  step (`honest_party_words`, `WordsAux/Party.lean`) and the network step (`honest_net_words`,
  `WordsAux/Net.lean`). Both read and write only the live word (`liveCode`/`toLive`), the reply word
  and the one payload word; neither touches the table view or the static words.

The `boot` field is not proved here: as stated it computes the least irreducible moduli
(`HonestWords.modulus`, `WordsAux/Boot.lean`), so it is re-stated after the static words become
bank words.
-/
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1600000
set_option synthInstance.maxSize 4096
namespace QromOT.BatchOT.Grouped.Lattice.Certified.HonestCert

variable (Sid : Type) [Global.Session Sid]

/-- **X5w: the `step` field of `HonestWords`.** -/
theorem honest_step_words (fake : Bool) : StepWords Sid fake :=
  ⟨honest_party_words Sid fake, honest_net_words Sid fake⟩

end QromOT.BatchOT.Grouped.Lattice.Certified.HonestCert
