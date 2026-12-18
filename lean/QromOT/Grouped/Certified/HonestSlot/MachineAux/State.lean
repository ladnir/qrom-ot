import QromOT.Grouped.Certified.HonestSlot.Clean
import QromOT.Grouped.Certified.Sender.MachineAux.Boot
import QromOT.Grouped.Certified.Controller.StateAux.Memory
import QromOT.Grouped.Certified.Reduction.Gate.BankParam

/-! # X5m1 (state): the state of the uniform honest-slot machine and its deterministic boot

The uniform both-honest reduction machine (`HonestSlot/Machine.lean`) keeps, at security
parameter `k`, an `HonestState Sid k`:

* the **stored descriptor banks** `loc` (local) and `for` (foreign): plain bank words (tag words;
  widths, modulus and coefficient words), the modulus value never validated (audit 4, fix (b);
  the binary `Efficiency/Sampling/Lookup.lean`), with a proof `wf` that they are well formed at
  `k` (`Gate.WellFormed`: tags, widths, word lengths). The typed semantics is defined from the
  stored words (`TableView`, `bankTable`, `bankBase`);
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
* `HonestState.readView st`: the view the honest parties read: the patch over the local bank
  table, **empty cache**. Its table `st.table` is `overlay st.patch (bankTable k st.loc)`; at a
  booted state it is the fixed patched table `t.honestTable ch` of the run (`table_tapeState`, by
  `ofSeeds_table`): allowed callers never program session `sid`, so the lazy book reads the boot
  table only (S4).

## The side word and the boot

The machine is booted from the input word of `honest_mixture_aux` in the layout of the
assembly (`slotInput z side c k τ x`, `Sender/AssemblyAux/Common.lean`):

  `honestInput tw cw z side x = inputWord tw cw (encProd (z, side)) x`

with `tw` the tape word, `cw` the context word, `z` the caller's auxiliary word, `side` the
machine's side word and `x` the sample word (`inputWord` and its projections are X4m1's). The
side word is the machine's **non-uniform advice**:

  `sideWord Sid Q k = encProd (formatWord Q, encProd (encList (localModuli k), encList (foreignModuli Sid k)))`

the **tape format** `Q` in unary and the 24 true modulus words (12 local, 12 foreign, in tag order;
`modulusBits` of `fieldWidth k d` resp. `foreignWidth Sid k d`). These are the only words of the
boot state that the machine cannot compute uniformly (audit 4, 1.1); they are copied, never
computed. The boot `bootState Sid k w` is a total deterministic function of `k` and `w`:

* it decodes the tape part with the fixed-width code `tapeCode Sid k (formatOf w)` (`readSome`);
  on failure it returns the explicit `defaultState k` (the default banks `defaultLoc k`,
  `defaultFor Sid k` with zero modulus words, empty lists, the coins of the all-zero simulator tape
  `SimState.tapeDefault`, start clock, empty lazy cache): it computes **no modulus word**;
* otherwise it returns `tapeStateWith (localModsOf w) (foreignModsOf w) t (bootChallenge k w)`: the
  banks of the tape's seeds with their modulus words replaced by those of the side word
  (`withModuli`) and normalized (`normBanks`), the patch `honestPatch (rowList k) (indexList k) t ch`, the empty cache, the
  tape's coins, the start clock `.start none none` and the empty lazy cache.

**`bootState_input`**: on the input word of a tape `t : HonestTape Sid k Q`, a context word, a
caller word, the side word `sideWord Sid Q k` and a sample, the boot is `tapeState t` (the true
banks `localBank k t.seed`, `foreignBank k t.foreign`) at the challenge of `honest_mixture_aux`
(`withModuli_self`, `moduliOf_localBank`, `moduliOf_foreignBank`).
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
open Cslib.Encoding (encProd encBits undelimit dropDelimited undelimit_delimit_append
  dropDelimited_delimit_append)
open Turing.MultiTapeTM (encList frames frames_encList encBits_apply)
open FS.Seeded FS.Growing Direct Gate SenderMachine

/-! ### The input word -/

/-- **The input word of the honest machine**: tape word `tw`, context word `cw`, the caller's
auxiliary word `z`, the side word `side`, sample word `x` (the layout of `slotInput`). -/
def honestInput (tw cw z side x : List Bool) : List Bool :=
  inputWord tw cw (encProd encBits encBits (z, side)) x

/-- The side part of an input word. -/
def sidePart (w : List Bool) : List Bool := dropDelimited (auxPart w)

/-- **The tape format of an input word**: the length of the first part of its side word. -/
def formatOf (w : List Bool) : ℕ := (undelimit (sidePart w)).length

/-- **The local modulus words of an input word** (the side word's second part, as frames). -/
def localModsOf (w : List Bool) : List (List Bool) := frames (undelimit (dropDelimited (sidePart w)))

/-- **The foreign modulus words of an input word** (the side word's third part, as frames). -/
def foreignModsOf (w : List Bool) : List (List Bool) :=
  frames (dropDelimited (dropDelimited (sidePart w)))

/-- The tape format `Q` in unary. -/
def formatWord (Q : ℕ) : List Bool := List.replicate Q true

@[simp] theorem length_formatWord (Q : ℕ) : (formatWord Q).length = Q := List.length_replicate

/-! ### The modulus words -/

/-- **The true local modulus words** at parameter `k`, in tag order: the least irreducible binary
polynomial of degree `fieldWidth k d` (`modulusBits`). Never computed by the machine: it is
non-uniform advice in the side word. -/
def localModuli (k : ℕ) : List (List Bool) :=
  List.ofFn fun i : Fin 12 => Cslib.BinaryField.modulusBits (fieldWidth k (purposeIndex.symm i))

variable (Sid : Type) [Global.Session Sid] in
/-- **The true foreign modulus words** at parameter `k`, in tag order. -/
def foreignModuli (k : ℕ) : List (List Bool) :=
  List.ofFn fun i : Fin 12 =>
    Cslib.BinaryField.modulusBits (foreignWidth Sid k (purposeIndex.symm i))

variable (Sid : Type) [Global.Session Sid] in
/-- **The side word** of tape format `Q` at parameter `k`: `Q` in unary, then the true local and
foreign modulus words. -/
def sideWord (Q k : ℕ) : List Bool :=
  encProd encBits encBits (formatWord Q,
    encProd (encList encBits) (encList encBits) (localModuli k, foreignModuli Sid k))

theorem poly_of_le {f g : ℕ → ℕ} (hg : PolynomiallyBounded g) (h : ∀ k, f k ≤ g k) :
    PolynomiallyBounded f := by
  obtain ⟨d, hd⟩ := hg
  exact ⟨d, Filter.EventuallyLE.trans (Filter.Eventually.of_forall h) hd⟩

theorem length_moduli_le {l : List (List Bool)} (hl : l.length = 12) {w : ℕ}
    (h : ∀ a ∈ l, a.length ≤ w) : (encList encBits l).length ≤ 12 * (2 * w + 1) := by
  rw [← hl]
  exact Turing.MultiTapeTM.length_encList_le encBits l h

variable (Sid : Type) [Global.Session Sid] in
/-- **The side word is polynomially long** for a polynomial tape format (`length_modulusBits`:
each modulus word of degree `w` has `w + 1` bits, `w ≤ gateWidth Sid k`). -/
theorem sideWord_poly {q : ℕ → ℕ} (hq : PolynomiallyBounded q) :
    PolynomiallyBounded fun k => (sideWord Sid (q k) k).length := by
  have hb : PolynomiallyBounded fun k => 2 * q k + 1 + (2 * (12 * (2 * (gateWidth Sid k + 1) + 1))
      + 1 + 12 * (2 * (gateWidth Sid k + 1) + 1)) := by
    have hw : PolynomiallyBounded fun k => 12 * (2 * (gateWidth Sid k + 1) + 1) :=
      (PolynomiallyBounded.const 12).mul (((PolynomiallyBounded.const 2).mul
        ((gateWidth_poly Sid).add (PolynomiallyBounded.const 1))).add (PolynomiallyBounded.const 1))
    exact (((PolynomiallyBounded.const 2).mul hq).add (PolynomiallyBounded.const 1)).add
      ((((PolynomiallyBounded.const 2).mul hw).add (PolynomiallyBounded.const 1)).add hw)
  refine poly_of_le hb fun k => ?_
  have hl := length_moduli_le (l := localModuli k) List.length_ofFn
    (w := gateWidth Sid k + 1) fun a ha => by
      obtain ⟨i, rfl⟩ := List.mem_ofFn.mp ha
      rw [Cslib.BinaryField.length_modulusBits (fieldWidth_ne k _)]
      exact Nat.succ_le_succ (fieldWidth_le (Sid := Sid) k _)
  have hf := length_moduli_le (l := foreignModuli Sid k) List.length_ofFn
    (w := gateWidth Sid k + 1) fun a ha => by
      obtain ⟨i, rfl⟩ := List.mem_ofFn.mp ha
      rw [Cslib.BinaryField.length_modulusBits (foreignWidth_ne k _)]
      exact Nat.succ_le_succ (foreignWidth_le (Sid := Sid) k _)
  simp only [sideWord, Cslib.Encoding.length_encProd, encBits_apply, length_formatWord]
  omega

section Parts
variable (tw cw z side x : List Bool)

@[simp] theorem tapePart_honestInput : tapePart (honestInput tw cw z side x) = tw :=
  tapePart_input _ _ _ _

@[simp] theorem sidePart_honestInput : sidePart (honestInput tw cw z side x) = side := by
  simp [sidePart, honestInput, Cslib.Encoding.encProd]

theorem bootChallenge_honestInput (k : ℕ) :
    bootChallenge k (honestInput tw cw z side x) =
      challengeOf k (assembleWord (k, encProd encBits encBits (cw, x))) :=
  bootChallenge_input _ _ _ _ k

variable {Sid : Type} [Global.Session Sid] in
theorem side_honestInput (Q k : ℕ) :
    formatOf (honestInput tw cw z (sideWord Sid Q k) x) = Q ∧
      localModsOf (honestInput tw cw z (sideWord Sid Q k) x) = localModuli k ∧
      foreignModsOf (honestInput tw cw z (sideWord Sid Q k) x) = foreignModuli Sid k := by
  have hid : (⇑encBits : List Bool → List Bool) = id := rfl
  refine ⟨?_, ?_, ?_⟩ <;>
    simp only [formatOf, localModsOf, foreignModsOf, sidePart_honestInput, sideWord,
      Cslib.Encoding.encProd_apply, encBits_apply, undelimit_delimit_append,
      dropDelimited_delimit_append, length_formatWord, frames_encList, hid, List.map_id]

end Parts

/-! ### The machine state -/

variable (Sid : Type) [Global.Session Sid]

/-- **The state of the uniform honest-slot machine** at security parameter `k`: the stored local
and foreign descriptor banks (plain words, never validated), boot patch, programmed cache (all
sessions), the tape coins read by the lazy book, and the lazy clock and cache. -/
structure HonestState (k : ℕ) where
  /-- The stored local descriptor bank (tag words; widths, modulus and coefficient words). -/
  loc : TableWords.Bank
  /-- The stored foreign descriptor bank; read by the gate, never by a party. -/
  «for» : TableWords.Bank
  /-- The stored banks are well formed at `k` (`Gate.WellFormed`: tags, widths, word lengths). -/
  wf : WellFormed Sid k loc «for» = true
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

/-- **The gate view of a state** (X4o): the stored banks, the patch and the local cells of the
cache. -/
def view [DecidableEq Sid] (sid : Sid) : TableView Sid :=
  ⟨k, st.loc, st.for, st.patch, localEntries sid st.cache⟩

@[simp] theorem view_k [DecidableEq Sid] (sid : Sid) : (st.view sid).k = k := rfl

/-- The foreign overlay rows of the whole cache. -/
def rows : Gate.Rows := foreignRows k st.cache

/-- **The gate parameter of a public evaluation** (X4g3 `viewParam`). -/
def param [DecidableEq Sid] (sid : Sid) : GateData := viewParam sid (st.view sid) st.rows

/-- **The view the honest parties read**: the patch over the local bank table, empty cache. -/
def readView : TableView Sid := ⟨k, st.loc, st.for, st.patch, []⟩

@[simp] theorem readView_k : st.readView.k = k := rfl

/-- **The table the honest parties read.** -/
def table : (shape k).Table := st.readView.table

theorem table_eq : st.table = overlay st.patch (TableWords.bankTable k st.loc) := rfl

end HonestState

/-! ### Modulus words of a bank -/

/-- The modulus words of a bank, in bank order. -/
def moduliOf (B : TableWords.Bank) : List (List Bool) := B.map fun e => e.2.2.1

/-- **A bank with its modulus words replaced**, in bank order (entries beyond the list are
dropped). -/
def withModuli (mods : List (List Bool)) (B : TableWords.Bank) : TableWords.Bank :=
  List.zipWith (fun md e => (e.1, (e.2.1, (md, e.2.2.2)))) mods B

theorem withModuli_self (B : TableWords.Bank) : withModuli (moduliOf B) B = B := by
  induction B with
  | nil => rfl
  | cons e B ih =>
    change (e.1, (e.2.1, (e.2.2.1, e.2.2.2))) :: withModuli (moduliOf B) B = e :: B
    rw [ih]

theorem moduliOf_localBank (k : ℕ) {m : ℕ} (c : Seed (polyHashes k) m) :
    moduliOf (localBank k c) = localModuli k := by
  simp only [moduliOf, localBank, List.map_ofFn]
  rfl

theorem moduliOf_foreignBank (k : ℕ) {m : ℕ} (c : ForeignSeed (polyForeign Sid k) m) :
    moduliOf (foreignBank k c) = foreignModuli Sid k := by
  simp only [moduliOf, foreignBank, List.map_ofFn]
  rfl

/-! ### Boot -/

/-- **The default state**: the default banks (`defaultLoc`, `defaultFor`: zero modulus words, no
coefficient; no `modulusBits`), empty patch and cache, the coins of the all-zero simulator tape,
the start clock and the empty lazy cache. -/
def defaultState (k : ℕ) : HonestState Sid k :=
  ⟨defaultLoc k, defaultFor Sid k, wellFormed_default k, [], [], (SimState.tapeDefault.val k).s,
    (SimState.tapeDefault.val k).k, (SimState.tapeDefault.val k).r, .start none none, (none, none)⟩

/-- **The state booted from an honest tape** and a challenge: the true banks of the tape's seeds,
the honest boot patch over the canonical lists, the empty cache, the tape's coins, the start clock
and the empty lazy cache (the initial state of X5g's `gateHonest`). -/
def tapeState {k Q : ℕ} (t : HonestTape Sid k Q) (ch : Switch.Challenge (shape k)) :
    HonestState Sid k :=
  ⟨localBank k t.seed, foreignBank k t.foreign, wellFormed_seeds k t.seed t.foreign,
    honestPatch (rowList k) (indexList k) t ch, [], t.sender, t.first, t.receiver,
    .start none none, (none, none)⟩

/-- **The state booted from an honest tape with given modulus words**: the banks of the tape's
seeds with their modulus words replaced (`withModuli`), normalized (`normBanks`: the default banks
unless well formed); the rest as `tapeState`. -/
def tapeStateWith {k Q : ℕ} (lm fm : List (List Bool)) (t : HonestTape Sid k Q)
    (ch : Switch.Challenge (shape k)) : HonestState Sid k :=
  ⟨(normBanks Sid k (withModuli lm (localBank k t.seed), withModuli fm (foreignBank k t.foreign))).1,
    (normBanks Sid k (withModuli lm (localBank k t.seed), withModuli fm (foreignBank k t.foreign))).2,
    wellFormed_normBanks k _, honestPatch (rowList k) (indexList k) t ch, [], t.sender, t.first,
    t.receiver, .start none none, (none, none)⟩

/-- **At the true modulus words** the booted state is the tape state. -/
theorem tapeStateWith_moduli {k Q : ℕ} (t : HonestTape Sid k Q) (ch : Switch.Challenge (shape k)) :
    tapeStateWith (localModuli k) (foreignModuli Sid k) t ch = tapeState t ch := by
  have h : normBanks Sid k (withModuli (localModuli k) (localBank k t.seed),
      withModuli (foreignModuli Sid k) (foreignBank k t.foreign)) =
      (localBank k t.seed, foreignBank k t.foreign) := by
    rw [← moduliOf_localBank k t.seed, ← moduliOf_foreignBank k t.foreign, withModuli_self,
      withModuli_self]
    exact normBanks_of (wellFormed_seeds k t.seed t.foreign)
  simp only [tapeStateWith, h]
  rfl

/-- The read view of a booted state is the view of the tape's typed seeds. -/
theorem readView_tapeState {k Q : ℕ} (t : HonestTape Sid k Q) (ch : Switch.Challenge (shape k)) :
    (tapeState t ch).readView =
      TableView.ofSeeds k t.seed t.foreign (honestPatch (rowList k) (indexList k) t ch) [] := rfl

/-- **The table of a booted state is the patched table of the run** (`ofSeeds_table`). -/
theorem table_tapeState {k Q : ℕ} (t : HonestTape Sid k Q) (ch : Switch.Challenge (shape k)) :
    (tapeState t ch).table = t.honestTable ch := by
  change (TableView.ofSeeds k t.seed t.foreign (honestPatch (rowList k) (indexList k) t ch)
    []).table = _
  rw [TableView.ofSeeds_table, overlay_nil]
  change overlay (tapePatch (rowList k) (indexList k) t _ ∅ _ ch) _ = _
  rw [tapePatch, overlay_patch (mem_rowList k) (mem_indexList k)]
  rfl

variable (Sid) in
/-- The boot at an explicit tape format `Q` and explicit modulus words. -/
def bootAt (k Q : ℕ) (lm fm : List (List Bool)) (w : List Bool) : HonestState Sid k :=
  match readSome (tapeCode Sid k Q) (tapePart w) with
  | none => defaultState k
  | some t => tapeStateWith lm fm t (bootChallenge k w)

variable (Sid) in
/-- **The boot of the uniform honest-slot machine**: a total deterministic function of `k` and the
input word; the tape format and the modulus words are read from the side word. -/
def bootState (k : ℕ) (w : List Bool) : HonestState Sid k :=
  bootAt Sid k (formatOf w) (localModsOf w) (foreignModsOf w) w

/-- **The boot on an input word** is the tape state at the challenge of `honest_mixture_aux`, when
the side word is `sideWord Sid Q k`. -/
theorem bootState_input {k Q : ℕ} (t : HonestTape Sid k Q) (cw z x : List Bool) :
    bootState Sid k (honestInput (tapeWord Sid k Q t) cw z (sideWord Sid Q k) x) =
      tapeState t (challengeOf k (assembleWord (k, encProd encBits encBits (cw, x)))) := by
  have ht : readSome (tapeCode Sid k Q)
      (tapePart (honestInput (tapeWord Sid k Q t) cw z (sideWord Sid Q k) x)) = some t := by
    rw [tapePart_honestInput]
    exact readSome_word _ t
  obtain ⟨h1, h2, h3⟩ := side_honestInput (Sid := Sid) (tapeWord Sid k Q t) cw z x Q k
  rw [bootState, h1, h2, h3, bootAt, ht]
  change tapeStateWith _ _ t (bootChallenge k _) = _
  rw [bootChallenge_honestInput, tapeStateWith_moduli]

end QromOT.BatchOT.Grouped.Lattice.Certified.HonestSlotMachine
