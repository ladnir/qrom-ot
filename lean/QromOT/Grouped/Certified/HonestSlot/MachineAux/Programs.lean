import QromOT.Grouped.Certified.Compile.Programs.Reply
import QromOT.Grouped.Certified.Compile.GatherAux.Table
import QromOT.Grouped.Certified.Seeded.Steps

/-! # X5m1 (programs): the reply and payload programs over the table fetcher

The lazy book step of the honest machine reads the table only through the reply program
`Reads.reply s k` and the payload program `Reads.payload s M δ u` (`MachineAux/Step.lean`). On
words both are compiled programs (X1p2b `Compiled.reply`, X1p4 `Compiled.payload`) instantiated at
X4o's classical table fetcher. This file fixes their indices and their exact types.

* `ReplyIndex Sid`: a table view, sender coins and a first packet at the view's parameter.
  `ReplyIndex.enc`: `encProd (TableView.enc Sid) (encProd encBits encBits)` of the view and the code
  words `word (State.sender k) s`, `word (Wire.first k) kf`; injective. Projections in the forms
  of the hypotheses of `Compiled.reply`: `view_ppt`, `k_ppt` (`hκ`), `s_ppt` (`hs`), `kf_ppt` (`hk`).
* `PayIndex Sid`: a table view, sender coins, pairs `M`, offset `δ`, correction `u`. `PayIndex.enc`:
  the view and the code words of `s`, `M` (`pairs`), `δ` (`bitsCode (label k)`), `u` (`flight5`);
  projections `view_ppt`, `k_ppt`, `s_ppt`, `M_ppt`, `δ_ppt`, `u_ppt` in the forms of the hypotheses
  of `Compiled.payload` (`audit/a3/Gather.lean`).
* `replyFetch Sid Op`, `payFetch Sid Op`: `tableFetch Sid Op` reindexed along the view
  (`Fetcher.comap`); both have the canonical orders (`replyFetch_orders`, `payFetch_orders`, from
  `tableFetch_orders`).
* **`ReplyProgram Sid Op`**, **`PayProgram Sid Op`**: the exact `Compiled` types of the two programs,
  and **`LazyPrograms Sid Op`**: both bundled. This bundle is the explicit argument of X5m1/X5m2
  (PLAN3 rule for unlanded packages). The integrator obtains
  - `reply` as `ReplyProgram.ofBody body` (X1p2b `Compiled.reply` at `replyFetch`, proved here),
    from X1p2a's compiled body `body : BodyProgram Sid Op`;
  - `payload` as `Compiled.payload (payFetch Sid Op) (payFetch_orders Sid Op) PayIndex.k_ppt
    PayIndex.s PayIndex.s_ppt PayIndex.M PayIndex.M_ppt PayIndex.δ PayIndex.δ_ppt PayIndex.u
    PayIndex.u_ppt` (X1p4).
* **`ReplyProgram.run_eq`**, **`PayProgram.run_eq`**: against every stateful oracle, the programs
  return the code words of `val b.view.table (Reads.reply b.s b.kf)` resp. `val b.view.table
  (Reads.payload b.s b.M b.δ b.u)` and leave the oracle state unchanged (`tableFetch_runWith`,
  `reply_reads`, `payload_reads`, `ReadsTo.returns`).
-/
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1600000
set_option synthInstance.maxSize 4096
namespace QromOT.BatchOT.Grouped.Lattice.Certified.HonestSlotMachine
open Cslib Cslib.Quantum Cslib.Crypto Cslib.Probability Cslib.Crypto.Protocols.UC.Quantum
open QromOT.BatchOTq QromOT.BatchOT.Grouped.Shape QromOT.BatchOT.Grouped.Shape.Encoding
open QromOT.BatchOT.Grouped.Lattice.FourWay
open QromOT.BatchOT.Grouped.Lattice.Certified.Seeded
open QromOT.BatchOT.Global.CertifiedNetworkPorts (word)
open QromOT.BatchOT.Global.CertifiedNetworkCodecs (pairs flight5 flight6)
open FS.Growing
open FourWay.State (sender)
open Turing.MultiTapeTM ComputableInPolyTime

variable (Sid : Type) [Global.Session Sid]

/-! ### The reply index -/

/-- **The index of a compiled reply**: a table view, sender coins and a first packet. -/
structure ReplyIndex where
  /-- The table view read by the sender. -/
  view : TableView Sid
  /-- The sender coins. -/
  s : (shape view.k).Sender
  /-- The first packet. -/
  kf : (shape view.k).First

namespace ReplyIndex
variable {Sid}

/-- The word data of an index. -/
abbrev Words := TableView Sid × List Bool × List Bool

variable (Sid) in
/-- Their encoding. -/
abbrev wordsEnc : Words (Sid := Sid) ↪ List Bool :=
  encProd (TableView.enc Sid) (encProd encBits encBits)

/-- The view and the code words of the sender coins and the first packet. -/
def words (b : ReplyIndex Sid) : Words (Sid := Sid) :=
  (b.view, word (sender b.view.k) b.s, word (Wire.first b.view.k) b.kf)

theorem words_injective : Function.Injective (words (Sid := Sid)) := by
  rintro ⟨v, s, kf⟩ ⟨v', s', kf'⟩ h
  simp only [words, Prod.mk.injEq] at h
  obtain ⟨rfl, hs, hk⟩ := h
  obtain rfl := (word _).injective hs
  obtain rfl := (word _).injective hk
  rfl

variable (Sid) in
/-- **The index word.** -/
def enc : ReplyIndex Sid ↪ List Bool :=
  ⟨fun b => wordsEnc Sid b.words, (wordsEnc Sid).injective.comp words_injective⟩

theorem words_ppt : ComputableInPolyTime (words (Sid := Sid)) (enc Sid) (wordsEnc Sid) :=
  ComputableInPolyTime.of_eq fun _ => rfl

/-- The view (`hf` of `tableFetch_runWith`). -/
theorem view_ppt : ComputableInPolyTime (ReplyIndex.view (Sid := Sid)) (enc Sid)
    (TableView.enc Sid) :=
  words_ppt.fst'

/-- The parameter, in unary (`hκ` of `Compiled.reply`). -/
theorem k_ppt : ComputableInPolyTime (fun b : ReplyIndex Sid => b.view.k) (enc Sid) encUnary :=
  TableView.k_ppt.comp view_ppt

/-- The sender coins (`hs` of `Compiled.reply`). -/
theorem s_ppt : ComputableInPolyTime (fun b : ReplyIndex Sid => word (sender b.view.k) b.s)
    (enc Sid) encBits :=
  words_ppt.snd'.fst'

/-- The first packet (`hk` of `Compiled.reply`). -/
theorem kf_ppt : ComputableInPolyTime (fun b : ReplyIndex Sid => word (Wire.first b.view.k) b.kf)
    (enc Sid) encBits :=
  words_ppt.snd'.snd'

end ReplyIndex

/-! ### The payload index -/

/-- **The index of a compiled payload**: a table view, sender coins, the pairs, the offset and the
correction. -/
structure PayIndex where
  /-- The table view read by the sender. -/
  view : TableView Sid
  /-- The sender coins. -/
  s : (shape view.k).Sender
  /-- The pairs. -/
  M : (batch view.k).Pairs
  /-- The offset. -/
  δ : (batch view.k).L
  /-- The correction. -/
  u : Correction (batch view.k)

namespace PayIndex
variable {Sid}

/-- The word data of an index. -/
abbrev Words := TableView Sid × List Bool × List Bool × List Bool × List Bool

variable (Sid) in
/-- Their encoding. -/
abbrev wordsEnc : Words (Sid := Sid) ↪ List Bool :=
  encProd (TableView.enc Sid) (encProd encBits (encProd encBits (encProd encBits encBits)))

/-- The view and the code words of the sender coins, the pairs, the offset and the correction. -/
def words (b : PayIndex Sid) : Words (Sid := Sid) :=
  (b.view, word (sender b.view.k) b.s, word (pairs (batch b.view.k) (Wire.fields b.view.k)) b.M,
    word (bitsCode (label b.view.k)) b.δ, word (flight5 (batch b.view.k) (Wire.fields b.view.k)) b.u)

theorem words_injective : Function.Injective (words (Sid := Sid)) := by
  rintro ⟨v, s, M, δ, u⟩ ⟨v', s', M', δ', u'⟩ h
  simp only [words, Prod.mk.injEq] at h
  obtain ⟨rfl, hs, hM, hδ, hu⟩ := h
  obtain rfl := (word _).injective hs
  obtain rfl := (word _).injective hM
  obtain rfl := (word _).injective hδ
  obtain rfl := (word _).injective hu
  rfl

variable (Sid) in
/-- **The index word.** -/
def enc : PayIndex Sid ↪ List Bool :=
  ⟨fun b => wordsEnc Sid b.words, (wordsEnc Sid).injective.comp words_injective⟩

theorem words_ppt : ComputableInPolyTime (words (Sid := Sid)) (enc Sid) (wordsEnc Sid) :=
  ComputableInPolyTime.of_eq fun _ => rfl

/-- The view (`hf` of `tableFetch_runWith`). -/
theorem view_ppt : ComputableInPolyTime (PayIndex.view (Sid := Sid)) (enc Sid)
    (TableView.enc Sid) :=
  words_ppt.fst'

/-- The parameter, in unary (`hκ` of `Compiled.payload`). -/
theorem k_ppt : ComputableInPolyTime (fun b : PayIndex Sid => b.view.k) (enc Sid) encUnary :=
  TableView.k_ppt.comp view_ppt

/-- The sender coins (`hs` of `Compiled.payload`). -/
theorem s_ppt : ComputableInPolyTime (fun b : PayIndex Sid => word (sender b.view.k) b.s)
    (enc Sid) encBits :=
  words_ppt.snd'.fst'

/-- The pairs (`hM` of `Compiled.payload`). -/
theorem M_ppt : ComputableInPolyTime
    (fun b : PayIndex Sid => word (pairs (batch b.view.k) (Wire.fields b.view.k)) b.M)
    (enc Sid) encBits :=
  words_ppt.snd'.snd'.fst'

/-- The offset (`hδ` of `Compiled.payload`). -/
theorem δ_ppt : ComputableInPolyTime (fun b : PayIndex Sid => word (bitsCode (label b.view.k)) b.δ)
    (enc Sid) encBits :=
  words_ppt.snd'.snd'.snd'.fst'

/-- The correction (`hu` of `Compiled.payload`). -/
theorem u_ppt : ComputableInPolyTime
    (fun b : PayIndex Sid => word (flight5 (batch b.view.k) (Wire.fields b.view.k)) b.u)
    (enc Sid) encBits :=
  words_ppt.snd'.snd'.snd'.snd'

end PayIndex

/-! ### The fetchers and the program types -/

section Programs
variable (Op : Type) [DecidableEq Op] [Finite Op]

/-- **The fetcher of the reply program**: X4o's table fetcher at the view of the index. -/
abbrev replyFetch : Fetcher Op (ReplyIndex.enc Sid) (fun b => b.view.k) :=
  (tableFetch Sid Op).comap (ReplyIndex.enc Sid) ReplyIndex.view ReplyIndex.view_ppt

/-- **The fetcher of the payload program**: X4o's table fetcher at the view of the index. -/
abbrev payFetch : Fetcher Op (PayIndex.enc Sid) (fun b => b.view.k) :=
  (tableFetch Sid Op).comap (PayIndex.enc Sid) PayIndex.view PayIndex.view_ppt

theorem replyFetch_orders : (replyFetch Sid Op).Orders :=
  (tableFetch_orders Sid).comap _ _ _

theorem payFetch_orders : (payFetch Sid Op).Orders :=
  (tableFetch_orders Sid).comap _ _ _

/-- **X1p2a's compiled body at the reply fetcher** (the argument of `Compiled.reply`). -/
abbrev BodyProgram :=
  Compiled (replyFetch Sid Op) (fun b : ReplyIndex Sid => Wire.body b.view.k)
    (fun b => Reads.makeBody b.s b.kf b.s.difference.val)

/-- **X1p2b's compiled reply at the reply fetcher.** -/
abbrev ReplyProgram :=
  Compiled (replyFetch Sid Op)
    (fun b : ReplyIndex Sid => (Wire.response b.view.k).prod (bitsCode (label b.view.k)))
    (fun b => Reads.reply b.s b.kf)

/-- **X1p4's compiled payload at the payload fetcher.** -/
abbrev PayProgram :=
  Compiled (payFetch Sid Op)
    (fun b : PayIndex Sid => flight6 (batch b.view.k) (Wire.fields b.view.k))
    (fun b => Reads.payload b.s b.M b.δ b.u)

/-- **The two programs of the lazy machine** (the explicit argument of X5m1/X5m2). -/
structure LazyPrograms where
  /-- The compiled reply (X1p2b). -/
  reply : ReplyProgram Sid Op
  /-- The compiled payload (X1p4). -/
  payload : PayProgram Sid Op

variable {Sid Op}

/-- **The reply program from X1p2a's compiled body**, by X1p2b's `Compiled.reply`. -/
def ReplyProgram.ofBody (body : BodyProgram Sid Op) : ReplyProgram Sid Op :=
  Compiled.reply (replyFetch Sid Op) (replyFetch_orders Sid Op) ReplyIndex.k_ppt
    (fun b => b.s) ReplyIndex.s_ppt (fun b => b.kf) ReplyIndex.kf_ppt body

/-! ### Runs against any oracle -/

/-- **The reply program returns the reply of the view's table**, leaving the oracle state
unchanged. -/
theorem ReplyProgram.run_eq (hp : ReplyProgram Sid Op) (b : ReplyIndex Sid) {State : Type}
    (oracle : Op × List Bool → StateT State PMF (List Bool)) (st : State) :
    ProbOracleComp.runWith oracle (hp.run b) st =
      PMF.pure (word ((Wire.response b.view.k).prod (bitsCode (label b.view.k)))
        (val b.view.table (Reads.reply b.s b.kf)), st) :=
  tableFetch_runWith (ReplyIndex.enc Sid) ReplyIndex.view ReplyIndex.view_ppt hp b
    ((reply_reads b.s b.kf).returns _) oracle st

/-- **The payload program returns the payload of the view's table**, leaving the oracle state
unchanged. -/
theorem PayProgram.run_eq (hp : PayProgram Sid Op) (b : PayIndex Sid) {State : Type}
    (oracle : Op × List Bool → StateT State PMF (List Bool)) (st : State) :
    ProbOracleComp.runWith oracle (hp.run b) st =
      PMF.pure (word (flight6 (batch b.view.k) (Wire.fields b.view.k))
        (val b.view.table (Reads.payload b.s b.M b.δ b.u)), st) :=
  tableFetch_runWith (PayIndex.enc Sid) PayIndex.view PayIndex.view_ppt hp b
    ((payload_reads b.s b.M b.δ b.u).returns _) oracle st

end Programs

end QromOT.BatchOT.Grouped.Lattice.Certified.HonestSlotMachine
