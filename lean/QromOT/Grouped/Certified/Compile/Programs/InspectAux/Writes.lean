import QromOT.Grouped.Certified.Controller.SenderAux.Ideal
import QromOT.Grouped.Certified.Compile.Programs.InspectAux.Branch

/-! # X1s2: the programming batch `submit (Encoding.writes f z K)` on words

`Encoding.writes f z K` (D0, `Grouped/BankWrite.lean`) is the outer bank writes, then the inner
bank writes, each over all cells in the order `enumIndex = enumProd enumG enumA`: position `t`
is group `t / 4` (`gAt`) and branch `t` in base two (`aAt`). The entries:

* outer: address `⟨.outer, g, a, z (g, a)⟩`, value `K (g, a) - (f g).1` (`outerE`);
* inner: address `⟨.inner, g, a, layout.inner (f g) a⟩`, value `z (g, a) - mask f (g, a)`
  (`innerE`, through the layout kernels `innerWord`, `viewWord`).

Every entry is delimited (`encList (setupEntry k)`); the request word carries the two routing
tags `true, true` (as `CtrlReceiver.submitW`). `writesW_exact` at fixed `k`; `writesReq_ppt`.
-/
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1600000
set_option synthInstance.maxSize 4096

namespace QromOT.BatchOT.Grouped.Lattice.Certified.InspectAux
open Cslib Cslib.Quantum Cslib.Crypto Cslib.Probability
open Cslib.Crypto.Protocols.UC Cslib.Crypto.Protocols.UC.Quantum
open Turing.MultiTapeTM ComputableInPolyTime
open QromOT.BatchOTq QromOT.BatchOT.Grouped.Shape QromOT.BatchOT.Grouped.Shape.Encoding
open QromOT.BatchOT.Global.CertifiedNetworkPorts (word)
open QromOT.BatchOT.Global.CertifiedPartyUniform (length_word word_prod)
open FS.Growing FourWay
open FourWay.LayoutKernel (blockWord blockWord_ppt block_pi bits_width' innerWord innerWord_ppt
  innerProgram_exact viewWord viewWord_ppt viewWord_exact dataCode padsCode)
open FourWay.LinearWord (addWord addWord_ppt addWord_exact)
open CheckAux (loop_ppt)
open Cslib.Encoding (delimit)

/-! ### Bank positions -/

theorem bits_sub {m : ℕ} (a b : Bits m) : a - b = a + b := by
  funext i
  show a i - b i = a i + b i
  rw [sub_eq_add_neg, ZMod.neg_eq_self_mod_two]

/-- The group of bank position `t`. -/
def gAt (k t : ℕ) : Fin (n k) := CheckAux.groupAt k (t / 4)

/-- The branch of bank position `t` (base two, modulo four). -/
def aAt (t : ℕ) : Layout.Digit := BodyAux.digitAt t

theorem gAt_val (k t : ℕ) (ht : t < n k * 4) : ((gAt k t : Fin (n k)) : ℕ) = t / 4 := by
  simp only [gAt, CheckAux.groupAt, CheckAux.clampFin]
  rw [if_pos (by omega)]

theorem aAt_val (t : ℕ) : (Wire.branchEquiv (aAt t) : ℕ) = t % 4 := by
  unfold aAt BodyAux.digitAt digitEquiv Wire.branchEquiv
  rw [Equiv.symm_trans_apply, Equiv.apply_symm_apply]
  rfl

theorem card_index (k : ℕ) : Fintype.card (shape k).G * Fintype.card (shape k).A = n k * 4 := by
  change Fintype.card (Fin (n k)) * Fintype.card Layout.Digit = _
  rw [BodyAux.card_digit, Fintype.card_fin]

theorem enumIndex_symm (k : ℕ) (t : Fin (Fintype.card (shape k).G * Fintype.card (shape k).A)) :
    (enumIndex (S := shape k)).symm t = (gAt k t, aAt t) := by
  have hA : Fintype.card (shape k).A = 4 := BodyAux.card_digit
  have ht : (t : ℕ) < n k * 4 := card_index k ▸ t.isLt
  change ((shape k).enumG.symm (finProdFinEquiv.symm t).1,
    (shape k).enumA.symm (finProdFinEquiv.symm t).2) = _
  refine Prod.ext (Fin.ext ?_) ?_
  · change ((finProdFinEquiv.symm t).1 : ℕ) = _
    rw [gAt_val k t ht, finProdFinEquiv_symm_apply, Fin.coe_divNat]
    generalize (t : ℕ) = q
    rw [hA]
  · change digitEnum.symm (finProdFinEquiv.symm t).2 = BodyAux.digitAt t
    rw [BodyAux.digitEnum_symm, finProdFinEquiv_symm_apply, Fin.coe_modNat]
    generalize (t : ℕ) = q
    rw [BodyAux.card_digit]
    simp only [BodyAux.digitAt, Nat.mod_mod]

/-! ### Block reads -/

/-- The block of group `g`, branch `a` in a grid of branch tuples. -/
theorem grid_block {X : Type} (c : BitCode X) {m : ℕ} (F : Fin m → Layout.Digit → X)
    (g : Fin m) (a : Layout.Digit) :
    blockWord c.width (Wire.branchEquiv a)
      (blockWord (Wire.branches c).width g (word ((Wire.branches c).pi m) F)) = word c (F g a) := by
  rw [block_pi]
  have h := block_pi c (fun t => F g (Wire.branchEquiv.symm t)) (Wire.branchEquiv a)
  rw [Equiv.symm_apply_apply] at h
  exact h

/-- The packet of the group of position `t`. -/
def pW (k : ℕ) (fw : List Bool) (t : ℕ) : List Bool := blockWord (Wire.packet k).width (t / 4) fw

/-- The pad `z (g, a)` of position `t`. -/
def zW (k : ℕ) (zw : List Bool) (t : ℕ) : List Bool :=
  blockWord (bitsCode (n k * 2)).width (t % 4)
    (blockWord (Wire.branches (bitsCode (n k * 2))).width (t / 4) zw)

/-- The key `K (g, a)` of position `t`. -/
def kW (k : ℕ) (Kw : List Bool) (t : ℕ) : List Bool :=
  blockWord (bitsCode (keySize k)).width (t % 4)
    (blockWord (Wire.branches (bitsCode (keySize k))).width (t / 4) Kw)

theorem pW_exact (k : ℕ) (f : (shape k).First) (t : ℕ) (ht : t < n k * 4) :
    pW k (word (Wire.first k) f) t = word (Wire.packet k) (f (gAt k t)) := by
  unfold pW
  rw [← gAt_val k t ht]
  exact block_pi _ f _

theorem zW_exact (k : ℕ) (z : (shape k).Masks) (t : ℕ) (ht : t < n k * 4) :
    zW k (word (Sample.maskCode k) z) t = word (bitsCode (n k * 2)) (z (gAt k t, aAt t)) := by
  unfold zW
  rw [← gAt_val k t ht, ← aAt_val t]
  exact grid_block (bitsCode (n k * 2)) (Function.curry z) (gAt k t) (aAt t)

theorem kW_exact (k : ℕ) (K : (shape k).Keys) (t : ℕ) (ht : t < n k * 4) :
    kW k (word (SimReadsAux.keysCode k) K) t = word (bitsCode (keySize k)) (K (gAt k t, aAt t)) := by
  unfold kW
  rw [← gAt_val k t ht, ← aAt_val t]
  exact grid_block (bitsCode (keySize k)) (Function.curry K) (gAt k t) (aAt t)

theorem key_take (k : ℕ) (p : Layout.Packet (batch k).Key (shape k).D) :
    (word (Wire.packet k) p).take (keySize k) = word (bitsCode (keySize k)) p.1 := by
  change (word ((bitsCode (keySize k)).prod (dataCode k)) p).take _ = _
  rw [word_prod]
  exact List.take_left' (by rw [length_word]; exact bits_width' _)

theorem data_drop (k : ℕ) (p : Layout.Packet (batch k).Key (shape k).D) :
    (word (Wire.packet k) p).drop (keySize k) = word (dataCode k) p.2 := by
  change (word ((bitsCode (keySize k)).prod (dataCode k)) p).drop _ = _
  rw [word_prod]
  exact List.drop_left' (by rw [length_word]; exact bits_width' _)

theorem pads_drop (k : ℕ) (v : (batch k).Pad × (batch k).Pad) :
    (word (padsCode k) v).drop (n k * 2) = word (bitsCode (n k * 2)) v.2 := by
  change (word ((bitsCode (n k * 2)).prod (bitsCode (n k * 2))) v).drop _ = _
  rw [word_prod]
  exact List.drop_left' (by rw [length_word]; exact bits_width' _)

/-! ### The entries -/

/-- The delimited outer entry of position `t`. -/
def outerE (k : ℕ) (fw zw Kw : List Bool) (t : ℕ) : List Bool :=
  delimit (@addressOf Unit formatSession () .outer
      (k, word (groupCode k) (gAt k t) ++ (word digitCode (aAt t) ++ zW k zw t)) ++
    addWord (kW k Kw t) ((pW k fw t).take (keySize k)) ++
    List.replicate (answerSize k - (answerCode k .outer).width) false)

/-- The delimited inner entry of position `t`. -/
def innerE (k : ℕ) (fw zw : List Bool) (t : ℕ) : List Bool :=
  delimit (@addressOf Unit formatSession () .inner
      (k, word (groupCode k) (gAt k t) ++ (word digitCode (aAt t) ++
        innerWord (k, word digitCode (aAt t), pW k fw t))) ++
    addWord (zW k zw t)
      ((viewWord (k, word digitCode (aAt t), (pW k fw t).drop (keySize k))).drop (n k * 2)) ++
    List.replicate (answerSize k - (answerCode k .inner).width) false)

theorem outerE_exact (k : ℕ) (f : (shape k).First) (z : (shape k).Masks) (K : (shape k).Keys)
    (t : ℕ) (ht : t < n k * 4) (i : (shape k).Index) (hi : i = (gAt k t, aAt t)) :
    outerE k (word (Wire.first k) f) (word (Sample.maskCode k) z) (word (SimReadsAux.keysCode k) K) t =
      delimit (setupEntry k ⟨⟨.outer, (i.1, i.2, z i)⟩, K i - (f i.1).1⟩) := by
  subst hi
  have hin : word (inputCode k .outer) (gAt k t, aAt t, z (gAt k t, aAt t)) =
      word (groupCode k) (gAt k t) ++ (word digitCode (aAt t) ++
        word (bitsCode (n k * 2)) (z (gAt k t, aAt t))) := by
    change word ((groupCode k).prod (digitCode.prod (bitsCode (n k * 2)))) _ = _
    rw [word_prod, word_prod]
  rw [setupEntry_eq, answer_valueWord, ← addressOf_fetchWord, hin, outerE, zW_exact k z t ht,
    kW_exact k K t ht, pW_exact k f t ht, key_take, addWord_exact, ← bits_sub, List.append_assoc]
  rfl

theorem innerE_exact (k : ℕ) (f : (shape k).First) (z : (shape k).Masks)
    (t : ℕ) (ht : t < n k * 4) (i : (shape k).Index) (hi : i = (gAt k t, aAt t)) :
    innerE k (word (Wire.first k) f) (word (Sample.maskCode k) z) t =
      delimit (setupEntry k ⟨⟨.inner, (i.1, i.2, (shape k).layout.inner (f i.1) i.2)⟩,
        z i - ((shape k).layout.view i.2 (f i.1).2).2⟩) := by
  subst hi
  have hin : word (inputCode k .inner)
      (gAt k t, aAt t, (shape k).layout.inner (f (gAt k t)) (aAt t)) =
      word (groupCode k) (gAt k t) ++ (word digitCode (aAt t) ++
        word ((batch k).keyCode.prod (batch k).padCode)
          ((shape k).layout.inner (f (gAt k t)) (aAt t))) := by
    change word ((groupCode k).prod (digitCode.prod ((bitsCode (keySize k)).prod
      (bitsCode (n k * 2))))) _ = _
    rw [word_prod, word_prod]
    rfl
  have hI : innerWord (k, word digitCode (aAt t), word (Wire.packet k) (f (gAt k t))) =
      word ((batch k).keyCode.prod (batch k).padCode)
        ((shape k).layout.inner (f (gAt k t)) (aAt t)) :=
    innerProgram_exact k (f (gAt k t)) (aAt t)
  rw [setupEntry_eq, answer_valueWord, ← addressOf_fetchWord, hin, innerE, zW_exact k z t ht,
    pW_exact k f t ht, hI, data_drop, viewWord_exact, pads_drop, addWord_exact, ← bits_sub,
    List.append_assoc]
  rfl

/-! ### The request word -/

/-- **The request word of `submit (Encoding.writes f z K)`**: the routing tags, the outer entries,
then the inner entries. -/
def writesW (k : ℕ) (fw zw Kw : List Bool) : List Bool :=
  true :: true :: ((List.range (n k * 4)).flatMap (outerE k fw zw Kw) ++
    (List.range (n k * 4)).flatMap (innerE k fw zw))

theorem flatMap_range_ofFn {m m' : ℕ} (h : m = m') (F : Fin m → List Bool) (F' : ℕ → List Bool)
    (hF : ∀ t : Fin m, F' t = F t) : (List.range m').flatMap F' = (List.ofFn F).flatten := by
  subst h
  rw [List.flatMap_def, List.map_range_eq_ofFn]
  exact congrArg _ (congrArg List.ofFn (funext hF))

theorem encList_slice {X I Y : Type} {V : X → Type} (enc : (Σ x, V x) ↪ List Bool)
    (A : Slice V I Y) {m : ℕ} (e : I ≃ Fin m) (v : I → Y) :
    encList enc (A.writes e v) =
      (List.ofFn fun t => delimit (enc ⟨A.cell (e.symm t), (A.code (e.symm t)).symm (v (e.symm t))⟩)).flatten := by
  change ((List.ofFn e.symm).map _).flatMap (delimit ∘ enc) = _
  rw [List.flatMap_def, List.map_map, List.map_ofFn]
  rfl

theorem writesW_exact (k : ℕ) (f : (shape k).First) (z : (shape k).Masks) (K : (shape k).Keys) :
    writesW k (word (Wire.first k) f) (word (Sample.maskCode k) z) (word (SimReadsAux.keysCode k) K) =
      routedIdeal.request k (.inr (.inr (Encoding.writes f z K)) : Sim.Net (shape k)) := by
  change _ = true :: true :: encList (setupEntry k) (Encoding.writes f z K)
  rw [Encoding.writes, encList_append, encList_slice, encList_slice, writesW]
  refine congrArg (fun w => true :: true :: w) (congrArg₂ (· ++ ·) ?_ ?_)
  · refine flatMap_range_ofFn (card_index k) _ _ fun t => ?_
    exact outerE_exact k f z K t (card_index k ▸ t.isLt) _ (enumIndex_symm k t)
  · refine flatMap_range_ofFn (card_index k) _ _ fun t => ?_
    exact innerE_exact k f z t (card_index k ▸ t.isLt) _ (enumIndex_symm k t)

/-! ### Polynomial time -/

section PPT
variable {I : Type} {e : I ↪ List Bool} {k : I → ℕ} {fw zw Kw : I → List Bool} {t : I → ℕ}

theorem pW_ppt (hk : ComputableInPolyTime k e encUnary) (hf : ComputableInPolyTime fw e encBits)
    (ht : ComputableInPolyTime t e encUnary) :
    ComputableInPolyTime (fun x => pW (k x) (fw x) (t x)) e encBits :=
  blockWord_ppt (Wire.width_packet.comp hk) (unary_div' ht (const 4)) hf

theorem zW_ppt (hk : ComputableInPolyTime k e encUnary) (hz : ComputableInPolyTime zw e encBits)
    (ht : ComputableInPolyTime t e encUnary) :
    ComputableInPolyTime (fun x => zW (k x) (zw x) (t x)) e encBits :=
  have w : ComputableInPolyTime (fun k => (bitsCode (n k * 2)).width) encUnary encUnary :=
    Wire.width_bits (unary_mul' n_ppt (const 2))
  blockWord_ppt (w.comp hk) (unary_mod' ht (const 4))
    (blockWord_ppt ((Wire.width_branches w).comp hk) (unary_div' ht (const 4)) hz)

theorem kW_ppt (hk : ComputableInPolyTime k e encUnary) (hK : ComputableInPolyTime Kw e encBits)
    (ht : ComputableInPolyTime t e encUnary) :
    ComputableInPolyTime (fun x => kW (k x) (Kw x) (t x)) e encBits :=
  have w : ComputableInPolyTime (fun k => (bitsCode (keySize k)).width) encUnary encUnary :=
    Wire.width_bits keySize_ppt
  blockWord_ppt (w.comp hk) (unary_mod' ht (const 4))
    (blockWord_ppt ((Wire.width_branches w).comp hk) (unary_div' ht (const 4)) hK)

theorem gW_ppt (hk : ComputableInPolyTime k e encUnary) (ht : ComputableInPolyTime t e encUnary) :
    ComputableInPolyTime (fun x => word (groupCode (k x)) (gAt (k x) (t x))) e encBits :=
  CheckAux.groupAt_ppt hk (unary_div' ht (const 4))

theorem aW_ppt (ht : ComputableInPolyTime t e encUnary) :
    ComputableInPolyTime (fun x => word digitCode (aAt (t x))) e encBits :=
  BodyAux.digitAt_ppt ht

theorem outerE_ppt (hk : ComputableInPolyTime k e encUnary) (hf : ComputableInPolyTime fw e encBits)
    (hz : ComputableInPolyTime zw e encBits) (hK : ComputableInPolyTime Kw e encBits)
    (ht : ComputableInPolyTime t e encUnary) :
    ComputableInPolyTime (fun x => outerE (k x) (fw x) (zw x) (Kw x) (t x)) e encBits :=
  have hadr := (fetchAddress_ppt .outer).comp (hk.prod (bitsAppend (gW_ppt hk ht)
    (bitsAppend (aW_ppt ht) (zW_ppt hk hz ht))))
  have hval := addWord_ppt (kW_ppt hk hK ht) (bitsTakeWithInput (pW_ppt hk hf ht) (keySize_ppt.comp hk))
  have hpad := (bitsReplicate false).comp
    (unary_sub' (answerSize_ppt.comp hk) ((answerWidth .outer).comp hk))
  ComputableInPolyTime.delimit.comp (bitsAppend (bitsAppend hadr hval) hpad)

theorem innerE_ppt (hk : ComputableInPolyTime k e encUnary) (hf : ComputableInPolyTime fw e encBits)
    (hz : ComputableInPolyTime zw e encBits) (ht : ComputableInPolyTime t e encUnary) :
    ComputableInPolyTime (fun x => innerE (k x) (fw x) (zw x) (t x)) e encBits :=
  have ha := aW_ppt ht
  have hp := pW_ppt hk hf ht
  have hadr := (fetchAddress_ppt .inner).comp (hk.prod (bitsAppend (gW_ppt hk ht)
    (bitsAppend ha (innerWord_ppt.comp (hk.prod (ha.prod hp))))))
  have hval := addWord_ppt (zW_ppt hk hz ht) (bitsDropWithInput
    (viewWord_ppt.comp (hk.prod (ha.prod (bitsDropWithInput hp (keySize_ppt.comp hk)))))
    (unary_mul' (n_ppt.comp hk) (const 2)))
  have hpad := (bitsReplicate false).comp
    (unary_sub' (answerSize_ppt.comp hk) ((answerWidth .inner).comp hk))
  ComputableInPolyTime.delimit.comp (bitsAppend (bitsAppend hadr hval) hpad)

theorem writesW_ppt (hk : ComputableInPolyTime k e encUnary) (hf : ComputableInPolyTime fw e encBits)
    (hz : ComputableInPolyTime zw e encBits) (hK : ComputableInPolyTime Kw e encBits) :
    ComputableInPolyTime (fun x => writesW (k x) (fw x) (zw x) (Kw x)) e encBits :=
  have p := ComputableInPolyTime.fst e encUnary
  have s := ComputableInPolyTime.snd e encUnary
  have hm := unary_mul' (n_ppt.comp hk) (const 4)
  bitsCons (const true) (bitsCons (const true) (bitsAppend
    (loop_ppt (f := fun q : I × ℕ => outerE (k q.1) (fw q.1) (zw q.1) (Kw q.1) q.2) hm
      (outerE_ppt (hk.comp p) (hf.comp p) (hz.comp p) (hK.comp p) s))
    (loop_ppt (f := fun q : I × ℕ => innerE (k q.1) (fw q.1) (zw q.1) q.2) hm
      (innerE_ppt (hk.comp p) (hf.comp p) (hz.comp p) s))))

end PPT

/-- **The `writesReq` field**: the request word from `(k, f, z, K)` words. -/
def writesReq (x : ℕ × (List Bool × (List Bool × List Bool))) : List Bool :=
  writesW x.1 x.2.1 x.2.2.1 x.2.2.2

theorem writesReq_ppt : ComputableInPolyTime writesReq
    (encProd encUnary (encProd encBits (encProd encBits encBits))) encBits :=
  have p := ComputableInPolyTime.fst encUnary (encProd encBits (encProd encBits encBits))
  have s := ComputableInPolyTime.snd encUnary (encProd encBits (encProd encBits encBits))
  have s₁ := (ComputableInPolyTime.fst encBits (encProd encBits encBits)).comp s
  have s₂ := ComputableInPolyTime.snd encBits (encProd encBits encBits)
  writesW_ppt p s₁ ((ComputableInPolyTime.fst encBits encBits).comp (s₂.comp s))
    ((ComputableInPolyTime.snd encBits encBits).comp (s₂.comp s))

theorem writesReq_exact (k : ℕ) (f : (shape k).First) (z : (shape k).Masks) (K : (shape k).Keys) :
    writesReq (k, word (Wire.first k) f, word (Sample.maskCode k) z,
        word (SimReadsAux.keysCode k) K) =
      routedIdeal.request k (.inr (.inr (Encoding.writes f z K)) : Sim.Net (shape k)) :=
  writesW_exact k f z K

end QromOT.BatchOT.Grouped.Lattice.Certified.InspectAux
