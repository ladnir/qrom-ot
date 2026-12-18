import QromOT.Grouped.Certified.Theorem
import QromOT.Grouped.Certified.Lowered
import QromOT.Grouped.Certified.Honest.Fetch
import QromOT.Grouped.Certified.Controller.Fetch
import QromOT.Grouped.Certified.Compile.Programs.Inspect
import QromOT.Grouped.Certified.Compile.Programs.InspectAux.Test
import QromOT.Grouped.Certified.HonestSlot.Words
import QromOT.Grouped.Certified.Honest.Assembly
import QromOT.Grouped.Certified.Controller.Assembly
import QromOT.Grouped.Certified.Controller.Sender
import QromOT.Grouped.Certified.Controller.Receiver
import QromOT.Grouped.Certified.Sender.BootWords
import QromOT.Grouped.Certified.Reduction.TableWords
import QromOT.Grouped.Certified.Sender.Final
import QromOT.Grouped.Certified.HonestSlot.Final
import QromOT.Grouped.Certified.Controller.Passive
import QromOT.Grouped.Certified.Compile.Programs.SimReads
import QromOT.Grouped.Certified.Compile.Programs.Network
import QromOT.Grouped.Certified.Compile.Programs.NetworkAux.Test
import QromOT.Grouped.Certified.Controller.Typed
import QromOT.Grouped.Certified.Controller.Ideal
import QromOT.Grouped.Certified.Controller.TypedAux.Branch
import QromOT.Grouped.Certified.Compile.Programs.Start
import QromOT.Grouped.Certified.Compile.Programs.Payload
import QromOT.Grouped.Certified.Compile.Programs.Body
import QromOT.Grouped.Certified.HonestSlot.Machine
import QromOT.Grouped.Certified.Compile.Programs.Check
import QromOT.Grouped.Certified.Compile.Programs.Reply
import QromOT.Grouped.Certified.Controller.Init
import QromOT.Grouped.Certified.Controller.Side
import QromOT.Grouped.Certified.Honest.Handle
import QromOT.Grouped.Certified.Sender.Machine
import QromOT.Grouped.Certified.Controller.Codec
import QromOT.Grouped.Certified.Controller.Mail
import QromOT.Grouped.Certified.Sender.Assembly
import QromOT.Grouped.Certified.HonestSlot.Assembly
import QromOT.Grouped.Certified.Compile.Gather
import QromOT.Grouped.Certified.Compile.GatherAux.Table
import QromOT.Grouped.Certified.Reduction.Gate.Scratch
import QromOT.Grouped.Certified.HonestSlot.Clean
import QromOT.Grouped.Certified.Controller.State
import QromOT.Grouped.Certified.Reduction.Gate.Run
import QromOT.Grouped.Certified.HonestSlot.Tape
import QromOT.Grouped.Certified.HonestSlot.Spike
import QromOT.Grouped.Certified.Honest.Party
import QromOT.Grouped.Certified.Honest.Init
import QromOT.Grouped.Certified.Reduction.Gate.Budget
import QromOT.Grouped.Certified.Honest.Side
import QromOT.Grouped.Certified.Sender.Direct
import QromOT.Grouped.Certified.Compile.Kernel.Layout
import QromOT.Grouped.Certified.Reduction.Gate.Spike
import QromOT.Grouped.Certified.Honest.State
import QromOT.Grouped.Certified.Compile.Kernel.Linear
import QromOT.Grouped.Certified.Reduction.Table
import QromOT.Grouped.Certified.Sender.Tape
import QromOT.Grouped.Certified.Compile.Vector
import QromOT.Grouped.Certified.Compile.Kernel.Regev
import QromOT.Grouped.Certified.Sample.Init
import QromOT.Grouped.Certified.Sample.Kernel
import QromOT.Grouped.Certified.Reduction.Closed
import QromOT.Grouped.Certified.Seeded.HonestForeign
import QromOT.Grouped.Certified.Compile.Core
import QromOT.Grouped.Certified.Context
import QromOT.Grouped.Certified.Seeded.ForeignPoly
import QromOT.Grouped.Certified.Seeded.HonestDegree
import QromOT.Grouped.Certified.Codes.SimEntry
import QromOT.Grouped.Certified.Codes.SimIdeal
import QromOT.Grouped.Certified.Codes.WireParty
import QromOT.Grouped.Certified.Codes.WireReal
import QromOT.Grouped.Certified.Seeded.SenderDegree

/-!
# Certified four-way OT

The proof of `QromOT.regev_realizes_four_way_ot` (`Certified/Theorem.lean`): an honest-party QPT
certificate and CSLib `Computational.Global.EmulatesOn` for the grouped four-way protocol, both
about the elementary (lowered) real family `realL` of `Certified/Lowered.lean`, and
`QromOT.regev_realizes_four_way_ot_real`, the emulation for the unlowered `real`. See
`FOUR-WAY-QPT.md` (handoff) and `FOUR-WAY-AUDIT.md` (audit and work plan).
-/
