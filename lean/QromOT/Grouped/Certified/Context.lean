import QromOT.Grouped.Certified.Context.Word
import QromOT.Grouped.Certified.Context.Eval

/-!
# W5: context word, challenge word and the uniform challenge evaluator

Handoff first milestone, steps 1 and 2 (`FOUR-WAY-QPT.md`; audit row L4b).

* `Context/Word.lean`: `rowWord`, `challengeWord` (injective, length `challengeSize`),
  `contextWord` (injective, length exactly `contextSize`), the total lookups `contextIndex`,
  `contextRow`, and the total decoder `challengeOf`.
* `Context/Eval.lean`: `assembleEval` on `encProd encUnary (encProd encBits encBits)`,
  `assembleWord` on the raw word-program input `encProd encUnary encBits`, the interface
  theorem `assemble_ppt`, and the factorization `wordTest_eq_word`.
-/
