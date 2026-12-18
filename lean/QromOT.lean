import QromOT.Theorem
import QromOT.Grouped.Certified.Theorem

/-!
# Batched oblivious transfer in a programmable global QROM

The entry point is QromOT.regev_realizes_ot. It proves strict polynomial-time
execution and computational quantum UC emulation with authenticated global access.
The only cryptographic hypothesis is decision LWE with quantum advice.

QromOT.regev_realizes_four_way_ot proves the same for the grouped four-way protocol on the
same control interface, for its lowered real family. QromOT.regev_realizes_four_way_ot_real
states the emulation for the unlowered real family.
-/
