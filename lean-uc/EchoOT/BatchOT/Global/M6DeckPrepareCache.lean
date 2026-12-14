import EchoOT.BatchOT.Global.M6DeckPrepareSplit
import EchoOT.BatchOT.Global.M6DeckPassiveLink
import EchoOT.BatchOT.Global.M6DeckBaseReader

/-! # Reuse a cached prefix without repeating any delivery -/

noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2400000
namespace EchoOT.BatchOT.Global.M6Profile

open Cslib Cslib.Quantum Cslib.Crypto Cslib.Crypto.Protocols.UC Cslib.Crypto.Protocols.UC.Quantum
open Cslib.Crypto.Protocols.UC.Quantum.Computational
open EchoOT.BatchOTq AuthenticatedLayout M6NetworkPorts M6NetworkBounds
open EchoOT.BatchOT.M6Hash
open M6Sender (KeyReplyPort Implementation)
open Turing.MultiTapeTM

variable {Sid : Type} [Session Sid] [DecidableEq Sid] {F : ℕ → Params}

variable (I : Instances F) (D : ∀ k, M6NetworkCodecs.Fields (F k))
    (sid : Sid)

open M6Fixed FS AuthReceiverReplay M6PartyUniform
open EchoOT.BatchOTq.Compact.PassiveReduction
open AuthenticatedAbsorb (direct)
open AuthReceiverReplayCaller (writeCost)
open Cslib.Probability.PMF (uniformOfFintype)
variable {coords : ∀ k, Codecs (F k)} {s : ℕ} {sidCode : Sid ↪ BitString s}
  {port : KeyReplyPort F}
  {circuit : DoubleCircuit encUnary (Sid := fun _ => Sid) (s := fun _ => s) (fun _ => sidCode) coords (fun _ => sid)}

open ComputableInPolyTime M6Prefix
open Cslib.Encoding (undelimit dropDelimited)
variable (c : ∀ k, BitCode (KeyMemory.Coins (F k) × KeyMemory.Memory (F k)))
    (d : ∀ k, KeyMemory.Coins (F k) × KeyMemory.Memory (F k))
    {X : Type} {enc : X ↪ List Bool}
    {k : X → ℕ} {st msg : X → List Bool}

open Cslib.Probability FullParallel M6Gate M6SetupWords

open M6FixedCodec M6HonestQPTFrame M6Rows
variable {matrix : ∀ k, BitCode (F k).RowPub}
  {T : ∀ k, M6HonestQPTState.TapeFields (F k)} [∀ k, Nonempty (F k).Row]

open M6HonestQPTField (Algebra Crypto)
open M6HonestQPTTags (CheckIndex)
open M6HonestQPTFirst (LocalWidths)
open M6HonestQPTSender (OddWord)
open M6HonestQPTReadWord (ReadFields)
open M6Private

variable {hide : ∀ j, Receiver.Rows.RowHiding (F j)}
    {tail : ∀ j, BitCode (hide j).Tail}

variable [∀ j, Nonempty (F j).Table]

omit [∀ j, Nonempty (F j).Row] in
theorem prepare_cached (cc : ∀ j, BitCode (HonestPublicState (hide j)))
    (tab : ∀ x, FixedTables.Tables (F (k x)))
    (ch : ∀ x, CorruptSender.Lattice.Challenge (F (k x)))
    (z : ∀ x, HonestPublicState (hide (k x)))
    (hb : ComputableInPolyTime (fun x => (z x).2.isSome) enc encBool)
    (hp : ComputableInPolyTime (fun x => word (cc (k x)) (z x)) enc encBits)
    (he : IsPPTOn enc encBits (fun x => (fun v => word (cc (k x)) (v.2, some v.1)) <$>
      (prepareHonest (hide (k x)) (tab x) (ch x) none).run (z x).1)) :
    IsPPTOn enc encBits (fun x => (fun v => word (cc (k x)) (v.2, some v.1)) <$>
      (prepareHonest (hide (k x)) (tab x) (ch x) (z x).2).run (z x).1) := by
  refine (IsPPTOn.cond hb hp.isPPTOn he).congr fun x => ?_
  generalize z x = p
  rcases p with ⟨s,_|a⟩
  · rfl
  · simp only [Option.isSome_some,ite_true,prepareHonest,StateT.run_pure,map_pure]

end EchoOT.BatchOT.Global.M6Profile
