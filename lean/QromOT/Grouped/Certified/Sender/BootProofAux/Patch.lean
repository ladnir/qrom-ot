import QromOT.Grouped.Certified.Sender.BootProofAux.Keys

/-! # X4b′ (patch): the entry words of the boot patch

`tapePatch` lists the outer-bank cells and the inner-bank cells over `indexList k` (groups, then
the four digits), then the matrix cells over the groups. Each entry word is the fetch address of
the cell (`addressOf` of its input word), the answer word and zero padding (`entry_eq`).

* outer cell `(g, a', masks (g, a'))`, answer `K (g, a') - (first g).1 = K (g, a') + (first g).1`;
* inner cell `(g, a', layout.inner (first g) a')`, answer `masks (g, a') - mask first (g, a')`;
* matrix cell `g`, answer `ch.1 g`.

`patchW_tape`: on a tape word, the entry words of `tapePatch`; `patchW_ppt`: polynomial time.
-/
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1600000
set_option synthInstance.maxSize 4096
namespace QromOT.BatchOT.Grouped.Lattice.Certified.SenderBoot
open Cslib Cslib.Crypto.Protocols.UC.Quantum
open Turing.MultiTapeTM ComputableInPolyTime
open QromOT.BatchOTq QromOT.BatchOT.Grouped.Shape QromOT.BatchOT.Grouped.Shape.Encoding
open QromOT.BatchOT.Grouped.Lattice.FourWay
open QromOT.BatchOT.Grouped.Lattice.Certified.Seeded
open QromOT.BatchOT.Global.CertifiedNetworkPorts (word)
open QromOT.BatchOT.Global.CertifiedPartyUniform (word_prod length_word HasWidth width_pi width_prod)
open LayoutKernel (blockWord blockWord_ppt block_pi branchIndex branches_block viewWord viewWord_ppt
  viewWord_fst viewWord_snd innerWord innerWord_ppt)
open LinearWord (addWord addWord_ppt addWord_exact)
open StartAux (groupAt groupAt_ppt key_sub)
open SenderMachine (digitList mem_digitList rowList indexList)
open Gate (tapePatch)
open FS.Growing

/-! ### Entry words -/

/-- The address word of an input word of purpose `d`. -/
abbrev addrW (d : Purpose) (k : ℕ) (xw : List Bool) : List Bool :=
  @addressOf Unit formatSession () d (k, xw)

/-- The zero padding of an answer of purpose `d`. -/
abbrev zerosW (d : Purpose) (k : ℕ) : List Bool :=
  List.replicate (answerSize k - (answerCode k d).width) false

theorem entry_eq (k : ℕ) (d : Purpose) (x : (shape k).Input d) (v : (shape k).Answer d) :
    setupEntry k ⟨⟨d, x⟩, v⟩ = addrW d k (word (inputCode k d) x) ++ word (answerCode k d) v ++
      zerosW d k := by
  rw [setupEntry_eq, answer_valueWord, ← addressOf_fetchWord, List.append_assoc]
  rfl

theorem pad_sub (k : ℕ) (a b : (batch k).Pad) : a - b = a + b := by
  funext j
  change a j - b j = a j + b j
  generalize a j = x
  generalize b j = y
  fin_cases x <;> fin_cases y <;> rfl

theorem map_indexList {β : Type} (k : ℕ) (F : (shape k).Index → β) :
    (indexList k).map F =
      (List.range (n k)).flatMap fun i => digitList.map fun a' => F (groupAt k i, a') := by
  simp only [indexList, rowList, SProd.sprod, List.product, List.map_flatMap, List.map_map]
  rw [List.flatMap_def, List.flatMap_def, map_finRange_groupAt]
  rfl

/-! ### The words -/

variable (Sid : Type) [Global.Session Sid]
variable (k Q : ℕ) (tw cw : List Bool)

/-- The group word of row `i`. -/
abbrev groupW (i : ℕ) : List Bool := word (groupCode k) (groupAt k i)

/-- The mask of index `(i, a')`. -/
def maskAt (i : ℕ) (a' : Layout.Digit) : List Bool :=
  blockWord (padW k) (branchIndex (word digitCode a')) (blockWord (mrowW k) i (maskS Sid k Q tw))

/-- The packet of row `i`. -/
def packAt (i : ℕ) : List Bool := blockWord (packW k) i (firstS Sid k Q tw)

/-- **The outer entry** of index `(i, a')`. -/
def outerE (b : Layout.Digit) (A : Finset Layout.Digit) (a : Layout.Digit) (i : ℕ) (a' : Layout.Digit) :
    List Bool :=
  addrW .outer k (groupW k i ++ (word digitCode a' ++ maskAt Sid k Q tw i a')) ++
    addWord (KW Sid k Q tw cw b A a i a') ((packAt Sid k Q tw i).take (keySize k)) ++ zerosW .outer k

/-- **The inner entry** of index `(i, a')`. -/
def innerE (i : ℕ) (a' : Layout.Digit) : List Bool :=
  addrW .inner k (groupW k i ++ (word digitCode a' ++ innerWord (k, word digitCode a', packAt Sid k Q tw i))) ++
    addWord (maskAt Sid k Q tw i a')
      ((viewWord (k, word digitCode a', (packAt Sid k Q tw i).drop (keySize k))).drop (n k * 2)) ++
    zerosW .inner k

/-- **The matrix entry** of row `i`. -/
def matE (i : ℕ) : List Bool := addrW .matrix k (groupW k i) ++ matW k cw i ++ zerosW .matrix k

/-- **The entry words of the boot patch.** -/
def patchW (b : Layout.Digit) (A : Finset Layout.Digit) (a : Layout.Digit) : List (List Bool) :=
  (List.range (n k)).flatMap (fun i => digitList.map (outerE Sid k Q tw cw b A a i)) ++
    (List.range (n k)).flatMap (fun i => digitList.map (innerE Sid k Q tw i)) ++
    (List.range (n k)).map (matE k cw)

/-! ### Exactness -/

variable {Sid k Q}
variable (t : SenderTape Sid k Q)

theorem maskAt_tape {i : ℕ} (hi : i < n k) (a' : Layout.Digit) :
    maskAt Sid k Q (tapeWord Sid k Q t) i a' = word (bitsCode (n k * 2)) (t.masks (groupAt k i, a')) := by
  rw [maskAt, maskS_tape]
  have hm : blockWord (mrowW k) i (word (TapeCode.masksCode k) t.masks) =
      word (Wire.branches (bitsCode (n k * 2))) (fun a => t.masks (groupAt k i, a)) := by
    conv_lhs => rw [← groupAt_val hi]
    exact block_pi (Wire.branches (bitsCode (n k * 2))) (Function.curry t.masks) (groupAt k i)
  rw [hm]
  exact branches_block (bitsCode (n k * 2)) _ _

theorem packAt_tape {i : ℕ} (hi : i < n k) :
    packAt Sid k Q (tapeWord Sid k Q t) i = word (Wire.packet k) (t.first (groupAt k i)) := by
  rw [packAt, firstS_tape]
  conv_lhs => rw [← groupAt_val hi]
  exact block_pi (Wire.packet k) t.first (groupAt k i)

theorem packAt_split {i : ℕ} (hi : i < n k) :
    packAt Sid k Q (tapeWord Sid k Q t) i = word (batch k).keyCode (t.first (groupAt k i)).1 ++
      word (LayoutKernel.dataCode k) (t.first (groupAt k i)).2 :=
  (packAt_tape t hi).trans (word_prod _ _ _)

theorem length_keyW (x : (batch k).Key) : (word (batch k).keyCode x).length = keySize k := by
  rw [length_word]; exact Nat.mul_one _

variable (cw : List Bool) (b : Layout.Digit) (A : Finset Layout.Digit) (a : Layout.Digit)

/-- The programmed keys of the boot patch. -/
abbrev keysOf : (shape k).Keys :=
  Switch.permute (shape k) t.receiver.choice b
    (Function.update (Switch.columns (S := shape k) (challengeOf k cw).1 A t.columns t.coins) a
      (challengeOf k cw).2)

theorem outerE_tape {i : ℕ} (hi : i < n k) (a' : Layout.Digit) :
    outerE Sid k Q (tapeWord Sid k Q t) cw b A a i a' =
      setupEntry k ⟨(outerBank (S := shape k) t.masks).cell (groupAt k i, a'),
        ((outerBank (S := shape k) t.masks).code (groupAt k i, a')).symm
          ((prescribe t.first t.masks (keysOf t cw b A a)).2 (groupAt k i, a'))⟩ := by
  change _ = setupEntry k ⟨⟨.outer, (groupAt k i, a', t.masks (groupAt k i, a'))⟩,
    keysOf t cw b A a (groupAt k i, a') - (t.first (groupAt k i)).1⟩
  rw [entry_eq, outerE, maskAt_tape t hi, KW_tape t cw b A a hi, packAt_split t hi,
    take_append_of (length_keyW _), key_sub]
  have hx : word (inputCode k .outer) (groupAt k i, a', t.masks (groupAt k i, a')) =
      groupW k i ++ (word digitCode a' ++ word (bitsCode (n k * 2)) (t.masks (groupAt k i, a'))) :=
    (word_prod _ _ _).trans (congrArg _ (word_prod _ _ _))
  rw [hx]
  exact congrArg (fun v => _ ++ v ++ _) (addWord_exact (m := keySize k) _ _)

theorem innerE_tape {i : ℕ} (hi : i < n k) (a' : Layout.Digit) :
    innerE Sid k Q (tapeWord Sid k Q t) i a' =
      setupEntry k ⟨(innerBank (S := shape k) t.first).cell (groupAt k i, a'),
        ((innerBank (S := shape k) t.first).code (groupAt k i, a')).symm
          ((prescribe t.first t.masks (keysOf t cw b A a)).1 (groupAt k i, a'))⟩ := by
  change _ = setupEntry k ⟨⟨.inner, (groupAt k i, a',
      (shape k).layout.inner (t.first (groupAt k i)) a')⟩,
    t.masks (groupAt k i, a') - mask t.first (groupAt k i, a')⟩
  rw [entry_eq, innerE, maskAt_tape t hi, pad_sub]
  have hin : innerWord (k, word digitCode a', packAt Sid k Q (tapeWord Sid k Q t) i) =
      word ((batch k).keyCode.prod (batch k).padCode)
        ((shape k).layout.inner (t.first (groupAt k i)) a') := by
    rw [packAt_tape t hi]
    exact LayoutKernel.innerProgram_exact k _ a'
  have hv : (viewWord (k, word digitCode a',
      (packAt Sid k Q (tapeWord Sid k Q t) i).drop (keySize k))).drop (n k * 2) =
      word (bitsCode (n k * 2)) (mask t.first (groupAt k i, a')) := by
    rw [packAt_split t hi, drop_append_of (length_keyW _)]
    exact viewWord_snd k a' _
  rw [hin, hv]
  have hx : word (inputCode k .inner) (groupAt k i, a', (shape k).layout.inner (t.first (groupAt k i)) a') =
      groupW k i ++ (word digitCode a' ++ word ((batch k).keyCode.prod (batch k).padCode)
        ((shape k).layout.inner (t.first (groupAt k i)) a')) :=
    (word_prod _ _ _).trans (congrArg _ (word_prod _ _ _))
  rw [hx]
  exact congrArg (fun v => _ ++ v ++ _) (addWord_exact (m := n k * 2) _ _)

theorem matE_tape {i : ℕ} (hi : i < n k) :
    matE k cw i = setupEntry k ⟨(shape k).matrices.cell (groupAt k i),
      (((shape k).matrices).code (groupAt k i)).symm ((challengeOf k cw).1 (groupAt k i))⟩ := by
  change _ = setupEntry k ⟨⟨.matrix, groupAt k i⟩, (challengeOf k cw).1 (groupAt k i)⟩
  rw [entry_eq, matE, matW_tape cw hi]
  rfl

/-- **The entry words of the boot patch of a tape**, from the tape word. -/
theorem patchW_tape :
    patchW Sid k Q (tapeWord Sid k Q t) cw b A a =
      (tapePatch (rowList k) (indexList k) t b A a (challengeOf k cw)).map (setupEntry k) := by
  rw [tapePatch, patchEntries, List.map_append, List.map_append, sliceEntries, sliceEntries,
    sliceEntries, List.map_map, List.map_map, List.map_map, map_indexList, map_indexList, rowList,
    map_finRange_groupAt, patchW]
  refine congrArg₂ _ (congrArg₂ _ ?_ ?_) ?_
  · refine List.flatMap_congr fun i hi => List.map_congr_left fun a' _ => ?_
    exact outerE_tape t cw b A a (List.mem_range.mp hi) a'
  · refine List.flatMap_congr fun i hi => List.map_congr_left fun a' _ => ?_
    exact innerE_tape t cw b A a (List.mem_range.mp hi) a'
  · exact List.map_congr_left fun i hi => matE_tape cw (List.mem_range.mp hi)

/-! ### Polynomial time -/

section PPT
variable {X : Type} {e : X ↪ List Bool} {k Q : X → ℕ} {tw cw : X → List Bool}
  (hk : ComputableInPolyTime k e encUnary) (hQ : ComputableInPolyTime Q e encUnary)
  (ht : ComputableInPolyTime tw e encBits) (hc : ComputableInPolyTime cw e encBits)
include hk hQ ht hc

section Row
variable {i : X → ℕ} (hi : ComputableInPolyTime i e encUnary)
include hi

omit hc in
theorem maskAt_ppt (a' : Layout.Digit) :
    ComputableInPolyTime (fun x => maskAt Sid (k x) (Q x) (tw x) (i x) a') e encBits :=
  blockWord_ppt (padW_ppt hk) (const _) (blockWord_ppt (mrowW_ppt hk) hi (maskS_ppt Sid hk hQ ht))

omit hc in
theorem packAt_ppt : ComputableInPolyTime (fun x => packAt Sid (k x) (Q x) (tw x) (i x)) e encBits :=
  blockWord_ppt (packW_ppt hk) hi (firstS_ppt Sid hk hQ ht)

omit hQ ht hc hi in
theorem zeros_ppt (d : Purpose) : ComputableInPolyTime (fun x => zerosW d (k x)) e encBits :=
  (bitsReplicate false).comp (unary_sub' (answerSize_ppt.comp hk) ((answerWidth d).comp hk))

theorem outerE_ppt (b : Layout.Digit) (A : Finset Layout.Digit) (a a' : Layout.Digit) :
    ComputableInPolyTime (fun x => outerE Sid (k x) (Q x) (tw x) (cw x) b A a (i x) a') e encBits := by
  have hx := bitsAppend (groupAt_ppt hk hi) (bitsAppend (const (word digitCode a')) (maskAt_ppt (Sid := Sid) hk hQ ht hi a'))
  have hA := (fetchAddress_ppt .outer).comp (hk.prod hx)
  exact bitsAppend (bitsAppend hA (addWord_ppt (KW_ppt hk hQ ht hc hi b A a a')
    (bitsTakeWithInput (packAt_ppt (Sid := Sid) hk hQ ht hi) (keySize_ppt.comp hk)))) (zeros_ppt hk _)

omit hc in
theorem innerE_ppt (a' : Layout.Digit) :
    ComputableInPolyTime (fun x => innerE Sid (k x) (Q x) (tw x) (i x) a') e encBits := by
  have hp := packAt_ppt (Sid := Sid) hk hQ ht hi
  have hx := bitsAppend (groupAt_ppt hk hi) (bitsAppend (const (word digitCode a'))
    (innerWord_ppt.comp (hk.prod ((const (word digitCode a')).prod hp))))
  have hA := (fetchAddress_ppt .inner).comp (hk.prod hx)
  have hv := bitsDropWithInput (viewWord_ppt.comp (hk.prod ((const (word digitCode a')).prod
    (bitsDropWithInput hp (keySize_ppt.comp hk))))) (unary_mul' (n_ppt.comp hk) (const 2))
  exact bitsAppend (bitsAppend hA (addWord_ppt (maskAt_ppt hk hQ ht hi a') hv))
    ((bitsReplicate false).comp (unary_sub' (answerSize_ppt.comp hk) ((answerWidth _).comp hk)))

omit hQ ht in
theorem matE_ppt : ComputableInPolyTime (fun x => matE (k x) (cw x) (i x)) e encBits := by
  have hA := (fetchAddress_ppt .matrix).comp (hk.prod (groupAt_ppt hk hi))
  exact bitsAppend (bitsAppend hA (matW_ppt hk hc hi))
    ((bitsReplicate false).comp (unary_sub' (answerSize_ppt.comp hk) ((answerWidth _).comp hk)))

end Row

/-- **The entry words of the boot patch are polynomial time.** -/
theorem patchW_ppt (b : Layout.Digit) (A : Finset Layout.Digit) (a : Layout.Digit) :
    ComputableInPolyTime (fun x => patchW Sid (k x) (Q x) (tw x) (cw x) b A a) e (encList encBits) := by
  have p := fst e encUnary
  have j := snd e encUnary
  have hk' := hk.comp p
  have hQ' := hQ.comp p
  have ht' := ht.comp p
  have hc' := hc.comp p
  have hr := ComputableInPolyTime.range.comp (n_ppt.comp hk)
  have ho := flatMapWithInput (f := fun x i => digitList.map (outerE Sid (k x) (Q x) (tw x) (cw x) b A a i))
    hr (mapConst digitList fun a' _ => outerE_ppt hk' hQ' ht' hc' j b A a a')
  have hn := flatMapWithInput (f := fun x i => digitList.map (innerE Sid (k x) (Q x) (tw x) i))
    hr (mapConst digitList fun a' _ => innerE_ppt hk' hQ' ht' j a')
  have hm := listTabulate (g := fun x i => matE (k x) (cw x) i) (n_ppt.comp hk) (matE_ppt hk' hc' j)
  exact listAppend' (listAppend' ho hn) hm

end PPT

end QromOT.BatchOT.Grouped.Lattice.Certified.SenderBoot
