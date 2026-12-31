import QromOT
import Checks.AxiomAudit
import QromOT.Concrete
import QromOT.Grouped
import QromOT.Grouped.Certified
import QromOT.Grouped.MarginalCoupling
import QromOT.Grouped.MaskTranslation
import QromOT.Grouped.SaltedMasks
import QromOT.Grouped.TailMoment
import QromOT.Grouped.Eight
import QromOT.Grouped.Decision
import QromOT.Grouped.EightCorrection
import QromOT.Grouped.EightFair
import QromOT.Grouped.EightAdaptive
import QromOT.Grouped.EightProtocol
import QromOT.Grouped.EightBoth
import QromOT.Grouped.EightHonestReduction
import QromOT.Grouped.EightTransitions
import QromOT.Grouped.EightReceiverSuffix
import QromOT.Grouped.EightReceiverBound
import QromOT.Grouped.EightKeyLive
import QromOT.Grouped.EightDecodeLive
import QromOT.Grouped.EightSenderBound
import QromOT.Grouped.EightTheorem
import QromOT.Grouped.EightSharedTheorem
import QromOT.Grouped.EightConcrete
import QromOT.Grouped.EightSpectrum
import QromOT.Grouped.EightFinal
import QromOT.Efficiency.Execution.HonestChallenge
import QromOT.Efficiency.Execution.HonestMLWE
import QromOT.Efficiency.Execution.ReplayMeter
import QromOT.Efficiency.Honest.Calls
import QromOT.Efficiency.Simulator.Link.Linked
import QromOT.Efficiency.Simulator.Link.Polynomial
import QromOT.Efficiency.Simulator.Offset
import QromOT.Global.Authenticated.Hops
import QromOT.Global.Authenticated.Receiver.ReplayCoupling
import QromOT.Global.Oracle.GlobalOTAll

/-!
# Full artifact check

Include the auxiliary reduction and execution lemmas that are independent
of the main emulation theorem. Applications need only `import QromOT`.
-/
