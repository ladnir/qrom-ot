import QromOT.Grouped.Certified.Reduction.Gate.BudgetAux.Length
import QromOT.Grouped.Certified.Reduction.Table

/-! # X4g3 (view): the gate parameter of a classical table view, in polynomial time

A reduction machine keeps X4o's classical table view `a : TableView Sid` (through a
polynomial-time projection of its state, the form of `tableFetch_runWith`) and the rows of the
foreign overlay. The gate it issues is at `viewParam sid a rows`, whose banks are the view's
stored banks `a.loc`, `a.for` (never validated). At the view of typed seeds,

  `viewParam sid (ofSeeds k c c' patch cache) (foreignRows k l') = gateParam k sid c c' (cache ++ patch) l'`

(`viewParam_foreignRows`). With `view_table` (`Spike.lean`) the local table of the gate is `a.table`.

* `localBank_eq`, `foreignBank_eq`: the gate banks of typed seeds are the descriptor banks
  `TableWords.bankOf` the view `ofSeeds` stores.
* `localRows_pairs`: a local overlay row is the view's word pair `(fetchWord k x, valueWord k x v)`
  with the target session word prepended to the address and the answer padded to `answerSize k`.
* **`viewParam_ppt`**: the parameter is polynomial time in the machine's index.
-/
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1600000
set_option synthInstance.maxSize 4096
namespace QromOT.BatchOT.Grouped.Lattice.Certified.Gate
open Cslib Cslib.Quantum Cslib.Crypto.Protocols.UC.Quantum
open QromOT.BatchOTq QromOT.BatchOT.Grouped.Shape QromOT.BatchOT.Grouped.Shape.Encoding
open QromOT.BatchOT.Grouped.Lattice.FourWay QromOT.BatchOT.CertifiedHash
open QromOT.BatchOT.Grouped.Lattice.Certified.Seeded
open QromOT.BatchOT.Global QromOT.BatchOT.Global.CertifiedPartyUniform
open QromOT.BatchOT.Global.CertifiedNetworkPorts QromOT.BatchOT.Global.CertifiedSetupWords
open Turing.MultiTapeTM ComputableInPolyTime
open FS.Seeded FS.Growing

variable {Sid : Type} [Session Sid]

/-! ### Banks -/

theorem localBank_eq (k : ℕ) {m : ℕ} (c : Seed (polyHashes k) m) :
    localBank k c = TableWords.bankOf (TableWords.localQuery k m c) := rfl

theorem foreignBank_eq (k : ℕ) {m : ℕ} (c : ForeignSeed (polyForeign Sid k) m) :
    foreignBank k c = TableWords.bankOf (TableWords.foreignQuery Sid k m c) := rfl

/-! ### Rows -/

/-- The gate row of a word pair of the view: session word prepended, answer padded. -/
def rowOf (sw : List Bool) (n : ℕ) (p : List Bool × List Bool) : List Bool × List Bool :=
  (sw ++ p.1, TableWords.padWord n p.2)

theorem address_fetch (k : ℕ) (sid : Sid) (x : (shape k).Address) :
    word (addressCode Sid k) (sid, x) = word Session.wire sid ++ fetchWord k x := by
  obtain ⟨d, y⟩ := x
  rw [address_word, fetchWord_eq]
  simp only [List.append_assoc]

theorem answer_pad (k : ℕ) (x : (shape k).Address) (v : (shape k).Value x) :
    List.ofFn (answerEmb k x v) = TableWords.padWord (answerSize k) (valueWord k x v) := by
  obtain ⟨d, y⟩ := x
  have hw := answer_fit k d
  rw [answer_word, TableWords.padWord, valueWord, List.take_append, List.take_of_length_le
    (by rw [length_word]; exact hw), List.take_replicate, length_word]
  congr 2
  dsimp only
  omega

theorem entryRow_pair (k : ℕ) (sid : Sid) (e : Entry k) :
    entryRow k (sid, e.1) e.2 =
      rowOf (word Session.wire sid) (answerSize k) (TableWords.entryPair k e) := by
  rw [entryRow, rowOf, TableWords.entryPair, address_fetch, answer_pad]

/-- **The local rows are the view's word pairs, re-addressed and padded.** -/
theorem localRows_pairs (k : ℕ) (sid : Sid) (l : List (Entry k)) :
    localRows k sid l =
      (l.map (TableWords.entryPair k)).map (rowOf (word Session.wire sid) (answerSize k)) := by
  rw [localRows, List.map_map]
  exact List.map_congr_left fun e _ => entryRow_pair k sid e

theorem rowOf_ppt : ComputableInPolyTime
    (fun p : (List Bool × ℕ) × (List Bool × List Bool) => rowOf p.1.1 p.1.2 p.2)
    (encProd (encProd encBits encUnary) (encProd encBits encBits)) (encProd encBits encBits) := by
  have hq := fst (encProd encBits encUnary) (encProd encBits encBits)
  have hp := snd (encProd encBits encUnary) (encProd encBits encBits)
  have hn := hq.snd'
  exact (bitsAppend hq.fst' hp.fst').prod
    (bitsTakeWithInput (bitsAppend hp.snd' ((bitsReplicate false).comp hn)) hn)

/-! ### The parameter of a view -/

/-- **The gate parameter of a table view** with given foreign overlay rows: the view's stored
banks `a.loc`, `a.for`, as stored. -/
def viewParam (sid : Sid) (a : TableView Sid) (rows : Rows) : GateData :=
  ((a.k, word Session.wire sid),
    ((a.loc, localRows a.k sid (a.cache ++ a.patch)), (a.for, rows)))

/-- **At the view of typed seeds** the gate parameter is `gateParam` of the seeds. -/
theorem viewParam_foreignRows (sid : Sid) (k : ℕ) {m m' : ℕ} (c : Seed (polyHashes k) m)
    (c' : ForeignSeed (polyForeign Sid k) m') (patch cache : List (Entry k))
    (l' : List (ForeignEntry Sid k)) :
    viewParam sid (TableView.ofSeeds k c c' patch cache) (foreignRows k l') =
      gateParam k sid c c' (cache ++ patch) l' := rfl

/-- **The gate parameter is polynomial time** in any index projecting polynomially to a table
view and to the foreign rows. -/
theorem viewParam_ppt (sid : Sid) {β : Type} {j : β ↪ List Bool} {f : β → TableView Sid}
    (hf : ComputableInPolyTime f j (TableView.enc Sid)) {rows : β → Rows}
    (hr : ComputableInPolyTime rows j rowsEncoding) :
    ComputableInPolyTime (fun b => viewParam sid (f b) (rows b)) j gateEncoding := by
  have hd := TableView.data_ppt.comp hf
  have hk : ComputableInPolyTime (fun b => (f b).k) j encUnary := hd.fst'
  have hbl : ComputableInPolyTime (fun b => (f b).loc) j bankEncoding := hd.snd'.fst'
  have hbf : ComputableInPolyTime (fun b => (f b).for) j bankEncoding := hd.snd'.snd'.fst'
  have hpairs : ComputableInPolyTime
      (fun b => ((f b).cache ++ (f b).patch).map (TableWords.entryPair (f b).k)) j
      TableWords.pairsEnc := by
    have hc : ComputableInPolyTime (fun b => (f b).cache.map (TableWords.entryPair (f b).k)) j
        TableWords.pairsEnc := hd.snd'.snd'.snd'.snd'
    have hp : ComputableInPolyTime (fun b => (f b).patch.map (TableWords.entryPair (f b).k)) j
        TableWords.pairsEnc := hd.snd'.snd'.snd'.fst'
    convert (listAppend _).comp (hc.prod hp) using 1
    funext b
    simp only [Function.comp_apply, List.map_append]
  have hpar : ComputableInPolyTime (fun b => (word Session.wire sid, answerSize (f b).k)) j
      (encProd encBits encUnary) := (const _).prod (answerSize_ppt.comp hk)
  have hrows : ComputableInPolyTime (fun b => localRows (f b).k sid ((f b).cache ++ (f b).patch))
      j rowsEncoding := by
    convert mapWithInput hpairs (f := fun b p =>
      rowOf (word Session.wire sid) (answerSize (f b).k) p)
      (rowOf_ppt.comp ((hpar.comp (fst _ _)).prod (snd _ _))) using 1
    funext b
    rw [localRows_pairs]
  exact (hk.prod (const _)).prod ((hbl.prod hrows).prod (hbf.prod hr))

end QromOT.BatchOT.Grouped.Lattice.Certified.Gate
