import QromOT.Grouped.Certified.HonestSlot.Clean
import QromOT.Grouped.Certified.Sender.MachineAux.Boot
import QromOT.Grouped.Certified.Controller.StateAux.Memory

/-! # X5m1 (state): the state of the uniform honest-slot machine and its deterministic boot

The uniform both-honest reduction machine (`HonestSlot/Machine.lean`) keeps, at security
parameter `k`, an `HonestState Sid k`:

* the seed degrees `m`, `m'` and the seeds `seed`, `foreign` of the local and foreign seeded
  tables (`polyHashes k`, `polyForeign Sid k`), as in X4m1's `SenderState`;
* the boot patch `patch` (typed entries, first match wins): X5g's `honestPatch` of the tape;
* the programmed cache `cache` (`CacheList`, every session, newest batch first);
* the tape coins the lazy book reads: the sender coins `sender`, the first packet `first`, the
  receiver coins `receiver` (only `receiver.choice` and `receiver.matrix` are used);
* the lazy clock `clock` and the lazy cache `lazy` (`Lazy.Cache`: the read reply and the shown
  payload), the state of W8's `Lazy.lazyStep`.

Views (both are X4o `TableView`s, so `tableFetch` and `view_guarded_ppt` apply):

* `HonestState.view sid st`: the gate view (local cells of the cache over the patch); with
  `rows st = foreignRows k st.cache` it gives the gate parameter `param sid st = viewParam sid
  (st.view sid) st.rows` of a public evaluation (X4g3), as for the sender.
* `HonestState.readView st`: the view the honest parties read: the patch over the seeded local
  table, **empty cache**. Its table `st.table` is the fixed patched table `t.honestTable ch` of
  the run (`table_tape`): allowed callers never program session `sid`, so the lazy book reads the
  boot table only (S4).

## Boot

The machine is booted from the input word of `honest_mixture_aux` in the layout of the
assembly (`slotInput z side c k τ x`, `Sender/AssemblyAux/Common.lean`):

  `honestInput tw cw z side x = inputWord tw cw (encProd (z, side)) x`

with `tw` the tape word, `cw` the context word, `z` the caller's auxiliary word, `side` the
machine's side word and `x` the sample word (`inputWord` and its projections are X4m1's). The side
word carries the **tape format** `Q` in unary: `formatOf w = (sidePart w).length` (take
`side k := formatWord (q k)`). The boot `bootState Sid k w` is a total deterministic function of
`k` and `w`:

* it decodes the tape part with the fixed-width code `tapeCode Sid k (formatOf w)` (`readSome`);
  on failure it returns the explicit `defaultState k` (zero-degree seeds, empty lists, the coins
  of the all-zero simulator tape `SimState.tapeDefault`, start clock, empty lazy cache);
* otherwise it returns `tapeState t (bootChallenge k w)`: the tape's seeds, the patch
  `honestPatch (rowList k) (indexList k) t ch`, the empty cache, the tape's coins, the start clock
  `.start none none` and the empty lazy cache.

**`bootState_input`**: on the input word of a tape `t : HonestTape Sid k Q`, a context word, a
caller word, a side word of length `Q` and a sample, the boot is `tapeState t` at the challenge of
`honest_mixture_aux`.
-/
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1600000
set_option synthInstance.maxSize 4096
namespace QromOT.BatchOT.Grouped.Lattice.Certified.HonestSlotMachine
open Cslib Cslib.Quantum Cslib.Crypto.Protocols.UC Cslib.Crypto.Protocols.UC.Quantum
open QromOT.BatchOTq QromOT.BatchOT.Grouped.Shape QromOT.BatchOT.Grouped.Shape.Encoding
open QromOT.BatchOT.Grouped.Lattice.FourWay QromOT.BatchOT.Grouped.Lattice.Certified.Seeded
open QromOT.BatchOT.Global.CertifiedNetworkPorts (word)
open Cslib.Encoding (encProd encBits dropDelimited)
open FS.Seeded FS.Growing Direct Gate SenderMachine

/-! ### The input word -/

/-- **The input word of the honest machine**: tape word `tw`, context word `cw`, the caller's
auxiliary word `z`, the side word `side`, sample word `x` (the layout of `slotInput`). -/
def honestInput (tw cw z side x : List Bool) : List Bool :=
  inputWord tw cw (encProd encBits encBits (z, side)) x

/-- The side part of an input word. -/
def sidePart (w : List Bool) : List Bool := dropDelimited (auxPart w)

/-- **The tape format of an input word**: the length of its side part. -/
def formatOf (w : List Bool) : ℕ := (sidePart w).length

/-- **The side word of tape format `Q`**: `Q` in unary. -/
def formatWord (Q : ℕ) : List Bool := List.replicate Q true

@[simp] theorem length_formatWord (Q : ℕ) : (formatWord Q).length = Q := List.length_replicate

theorem formatWord_poly {q : ℕ → ℕ} (hq : PolynomiallyBounded q) :
    PolynomiallyBounded fun k => (formatWord (q k)).length := by
  simpa only [length_formatWord] using hq

section Parts
variable (tw cw z side x : List Bool)

@[simp] theorem tapePart_honestInput : tapePart (honestInput tw cw z side x) = tw :=
  tapePart_input _ _ _ _

@[simp] theorem sidePart_honestInput : sidePart (honestInput tw cw z side x) = side := by
  simp [sidePart, honestInput, Cslib.Encoding.encProd]

theorem formatOf_honestInput : formatOf (honestInput tw cw z side x) = side.length := by
  rw [formatOf, sidePart_honestInput]

theorem bootChallenge_honestInput (k : ℕ) :
    bootChallenge k (honestInput tw cw z side x) =
      challengeOf k (assembleWord (k, encProd encBits encBits (cw, x))) :=
  bootChallenge_input _ _ _ _ k

end Parts

/-! ### The machine state -/

variable (Sid : Type) [Global.Session Sid]

/-- **The state of the uniform honest-slot machine** at security parameter `k`: seed degrees and
seeds of both seeded tables, boot patch, programmed cache (all sessions), the tape coins read by
the lazy book, and the lazy clock and cache. -/
structure HonestState (k : ℕ) where
  /-- The local seed degree. -/
  m : ℕ
  /-- The foreign seed degree. -/
  m' : ℕ
  /-- The local seed. -/
  seed : Seed (polyHashes k) m
  /-- The foreign seed. -/
  foreign : ForeignSeed (polyForeign Sid k) m'
  /-- The boot patch, first match wins. -/
  patch : List (Σ x : (shape k).Address, (shape k).Value x)
  /-- The programmed cache of every session, newest batch first. -/
  cache : CacheList (shape k) Sid
  /-- The sender coins. -/
  sender : (shape k).Sender
  /-- The first packet. -/
  first : (shape k).First
  /-- The receiver coins (the lazy book reads `choice` and `matrix`). -/
  receiver : (shape k).Receiver
  /-- The lazy clock. -/
  clock : PublicRun.Clock (batch k)
  /-- The lazy cache: the read reply and the shown payload. -/
  lazy : Lazy.Cache (shape k)

variable {Sid}

namespace HonestState
variable {k : ℕ} (st : HonestState Sid k)

/-- **The gate view of a state** (X4o): the seeds, the patch and the local cells of the cache. -/
def view [DecidableEq Sid] (sid : Sid) : TableView Sid :=
  TableView.ofSeeds k st.seed st.foreign st.patch (localEntries sid st.cache)

@[simp] theorem view_k [DecidableEq Sid] (sid : Sid) : (st.view sid).k = k := rfl

/-- The foreign overlay rows of the whole cache. -/
def rows : Gate.Rows := foreignRows k st.cache

/-- **The gate parameter of a public evaluation** (X4g3 `viewParam`). -/
def param [DecidableEq Sid] (sid : Sid) : GateData := viewParam sid (st.view sid) st.rows

/-- **The view the honest parties read**: the patch over the seeded local table, empty cache. -/
def readView : TableView Sid := TableView.ofSeeds k st.seed st.foreign st.patch []

@[simp] theorem readView_k : st.readView.k = k := rfl

/-- **The table the honest parties read.** -/
def table : (shape k).Table := st.readView.table

theorem table_eq : st.table = overlay st.patch (Seeded.table (polyHashes k) st.seed) :=
  TableView.ofSeeds_table k st.seed st.foreign st.patch []

end HonestState

/-! ### Boot -/

/-- **The default state**: zero-degree seeds, empty patch and cache, the coins of the all-zero
simulator tape, the start clock and the empty lazy cache. -/
def defaultState (k : ℕ) : HonestState Sid k :=
  ⟨0, 0, fun _ _ i => i.elim0, fun _ _ i => i.elim0, [], [], (SimState.tapeDefault.val k).s,
    (SimState.tapeDefault.val k).k, (SimState.tapeDefault.val k).r, .start none none, (none, none)⟩

/-- **The state booted from an honest tape** and a challenge: the tape's seeds, the honest boot
patch over the canonical lists, the empty cache, the tape's coins, the start clock and the empty
lazy cache (the initial state of X5g's `gateHonest`). -/
def tapeState {k Q : ℕ} (t : HonestTape Sid k Q) (ch : Switch.Challenge (shape k)) :
    HonestState Sid k :=
  ⟨degree k Q, 2 * Q, t.seed, t.foreign, honestPatch (rowList k) (indexList k) t ch, [], t.sender,
    t.first, t.receiver, .start none none, (none, none)⟩

/-- **The table of a booted state is the patched table of the run.** -/
theorem table_tapeState {k Q : ℕ} (t : HonestTape Sid k Q) (ch : Switch.Challenge (shape k)) :
    (tapeState t ch).table = t.honestTable ch := by
  rw [HonestState.table_eq]
  change overlay (tapePatch (rowList k) (indexList k) t _ ∅ _ ch) _ = _
  rw [tapePatch, overlay_patch (mem_rowList k) (mem_indexList k)]
  rfl

variable (Sid) in
/-- The boot at an explicit tape format `Q`. -/
def bootAt (k Q : ℕ) (w : List Bool) : HonestState Sid k :=
  match readSome (tapeCode Sid k Q) (tapePart w) with
  | none => defaultState k
  | some t => tapeState t (bootChallenge k w)

variable (Sid) in
/-- **The boot of the uniform honest-slot machine**: a total deterministic function of `k` and the
input word; the tape format is read from the side word. -/
def bootState (k : ℕ) (w : List Bool) : HonestState Sid k := bootAt Sid k (formatOf w) w

/-- **The boot on an input word** is the tape state at the challenge of `honest_mixture_aux`, when
the side word has the length of the tape format. -/
theorem bootState_input {k Q : ℕ} (t : HonestTape Sid k Q) (cw z side x : List Bool)
    (hside : side.length = Q) :
    bootState Sid k (honestInput (tapeWord Sid k Q t) cw z side x) =
      tapeState t (challengeOf k (assembleWord (k, encProd encBits encBits (cw, x)))) := by
  have ht : readSome (tapeCode Sid k Q) (tapePart (honestInput (tapeWord Sid k Q t) cw z side x)) =
      some t := by
    rw [tapePart_honestInput]
    exact readSome_word _ t
  rw [bootState, formatOf_honestInput, hside, bootAt, ht, bootChallenge_honestInput]

end QromOT.BatchOT.Grouped.Lattice.Certified.HonestSlotMachine
