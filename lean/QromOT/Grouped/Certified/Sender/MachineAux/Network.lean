import QromOT.Grouped.Certified.Sender.MachineAux.Boot

/-! # X4m1 (network): the index of a compiled network activation over the table fetcher

The network activations of the uniform sender machine are computed by X1n's `Compiled.network`,
instantiated at X4o's classical table fetcher. This file fixes the index of that instance.

* `NetIndex Sid`: a table view, a corruption set, a schedule and a memory at the view's parameter.
* `NetIndex.enc`: `encProd (TableView.enc Sid) (encProd (encFinite _) (encProd encBits encBits))`
  of the view, the set, the schedule word and the memory word (`NetIndex.words`); injective.
* `NetIndex.view_ppt`, `k_ppt`, `C_ppt`, `q_ppt`, `mem_ppt`: the projections, in the forms of the
  hypotheses `hf`, `hκ`, `hC`, `hq`, `hst` of `Compiled.network` (`audit/a3/Gather.lean`).
* `netFetch Sid Op = (tableFetch Sid Op).comap NetIndex.enc NetIndex.view NetIndex.view_ppt`.
* **`NetProgram Sid Op`**: the type of X1n's program at this fetcher,
  `Compiled (netFetch Sid Op) (fun b => (Wire.realReply b.view.k).prod (memoryCodeX2.code b.view.k))
  (fun b => network b.C b.q b.mem)`. It is the explicit argument of X4m1/X4m2 (PLAN3 rule for
  unlanded packages). The integrator obtains it as
  `Compiled.network (netFetch Sid Op) ((tableFetch_orders Sid).comap …) NetIndex.k_ppt
  NetIndex.C NetIndex.C_ppt NetIndex.q NetIndex.q_ppt NetIndex.mem NetIndex.mem_ppt`.
* **`NetProgram.run_eq`**: against every stateful oracle the program returns the code word of
  `networkAt b.view.table b.C b.q b.mem` and leaves the oracle state unchanged
  (`tableFetch_runWith`, `network_returns`).
-/
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1600000
set_option synthInstance.maxSize 4096
namespace QromOT.BatchOT.Grouped.Lattice.Certified.SenderMachine
open Cslib Cslib.Quantum Cslib.Crypto Cslib.Probability Cslib.Crypto.Protocols.UC.Quantum
open QromOT.BatchOTq QromOT.BatchOT.Grouped.Shape QromOT.BatchOT.Grouped.Shape.Encoding
open QromOT.BatchOT.Grouped.Lattice.FourWay
open QromOT.BatchOT.Global.CertifiedNetworkPorts (word)
open Turing.MultiTapeTM ComputableInPolyTime

variable (Sid : Type) [Global.Session Sid]

/-- **The index of a compiled network activation**: a table view, a corruption set, a schedule
and a memory at the view's parameter. -/
structure NetIndex where
  /-- The table view read by the honest parties. -/
  view : TableView Sid
  /-- The corruption set. -/
  C : Finset (Fin 2)
  /-- The scheduled activation. -/
  q : (shape view.k).Schedule
  /-- The memory of both parties. -/
  mem : (shape view.k).Memory

namespace NetIndex
variable {Sid}

/-- The word data of an index. -/
abbrev Words := TableView Sid × Finset (Fin 2) × List Bool × List Bool

variable (Sid) in
/-- Their encoding. -/
abbrev wordsEnc : Words (Sid := Sid) ↪ List Bool :=
  encProd (TableView.enc Sid) (encProd (encFinite (Finset (Fin 2))) (encProd encBits encBits))

/-- The view, the set, the schedule word and the memory word. -/
def words (b : NetIndex Sid) : Words (Sid := Sid) :=
  (b.view, b.C, word (Wire.schedule b.view.k) b.q, word (memoryCodeX2.code b.view.k) b.mem)

theorem words_injective : Function.Injective (words (Sid := Sid)) := by
  rintro ⟨v, C, q, m⟩ ⟨v', C', q', m'⟩ h
  simp only [words, Prod.mk.injEq] at h
  obtain ⟨rfl, rfl, hq, hm⟩ := h
  obtain rfl := (word _).injective hq
  obtain rfl := (word _).injective hm
  rfl

variable (Sid) in
/-- **The index word.** -/
def enc : NetIndex Sid ↪ List Bool :=
  ⟨fun b => wordsEnc Sid b.words, (wordsEnc Sid).injective.comp words_injective⟩

theorem words_ppt : ComputableInPolyTime (words (Sid := Sid)) (enc Sid) (wordsEnc Sid) :=
  ComputableInPolyTime.of_eq fun _ => rfl

/-- The view, polynomial time (`hf` of `tableFetch_runWith`). -/
theorem view_ppt : ComputableInPolyTime (NetIndex.view (Sid := Sid)) (enc Sid) (TableView.enc Sid) :=
  words_ppt.fst'

/-- The parameter, in unary (`hκ` of `Compiled.network`). -/
theorem k_ppt : ComputableInPolyTime (fun b : NetIndex Sid => b.view.k) (enc Sid) encUnary :=
  TableView.k_ppt.comp view_ppt

/-- The corruption set (`hC` of `Compiled.network`). -/
theorem C_ppt : ComputableInPolyTime (NetIndex.C (Sid := Sid)) (enc Sid)
    (encFinite (Finset (Fin 2))) :=
  words_ppt.snd'.fst'

/-- The schedule word (`hq` of `Compiled.network`). -/
theorem q_ppt : ComputableInPolyTime (fun b : NetIndex Sid => word (Wire.schedule b.view.k) b.q)
    (enc Sid) encBits :=
  words_ppt.snd'.snd'.fst'

/-- The memory word (`hst` of `Compiled.network`). -/
theorem mem_ppt : ComputableInPolyTime
    (fun b : NetIndex Sid => word (memoryCodeX2.code b.view.k) b.mem) (enc Sid) encBits :=
  words_ppt.snd'.snd'.snd'

end NetIndex

/-- **The fetcher of the network program**: X4o's table fetcher at the view of the index. -/
abbrev netFetch (Op : Type) [DecidableEq Op] [Finite Op] :
    Fetcher Op (NetIndex.enc Sid) (fun b => b.view.k) :=
  (tableFetch Sid Op).comap (NetIndex.enc Sid) NetIndex.view NetIndex.view_ppt

/-- **X1n's network program at the table fetcher** (the explicit argument of X4m1, X4m2). -/
abbrev NetProgram (Op : Type) [DecidableEq Op] [Finite Op] :=
  Compiled (netFetch Sid Op)
    (fun b : NetIndex Sid => (Wire.realReply b.view.k).prod (memoryCodeX2.code b.view.k))
    (fun b => network b.C b.q b.mem)

variable {Sid}

/-- **The network program returns the step of the view's table** against every stateful oracle,
leaving the oracle state unchanged. -/
theorem NetProgram.run_eq {Op : Type} [DecidableEq Op] [Finite Op] (hp : NetProgram Sid Op)
    (b : NetIndex Sid) {State : Type} (oracle : Op × List Bool → StateT State PMF (List Bool))
    (s : State) :
    ProbOracleComp.runWith oracle (hp.run b) s =
      PMF.pure (word ((Wire.realReply b.view.k).prod (memoryCodeX2.code b.view.k))
        (networkAt b.view.table b.C b.q b.mem), s) :=
  tableFetch_runWith (NetIndex.enc Sid) NetIndex.view NetIndex.view_ppt hp b
    (network_returns _ b.C b.q b.mem) oracle s

end QromOT.BatchOT.Grouped.Lattice.Certified.SenderMachine
