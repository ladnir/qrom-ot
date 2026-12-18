import QromOT.Grouped.Certified.Sender.BootProofAux.Valid

/-! # X4b′ (banks): the stored banks of a tape with given moduli, as words

`modBanks Sid k mods t` (`Sender/CertificateAux/Boot.lean`) is `normBanks` of the banks of the
tape's two seeds, with the modulus words taken from `mods`. Before normalization each bank is a
list over the twelve purposes (tag order) of a tag and a descriptor: the input and answer widths,
the modulus word from `mods`, and the coefficient words, which are the field-width blocks of the
purpose's block of the seed slice, in reverse order (`seededQuery`).

* `bankWords W desc l w`: cut `w` into consecutive blocks of widths `W d` along `l`, describe each.
* `rawLocal`, `rawForeign`: the two banks from the seed slices and the modulus words.
* `rawLocal_tape`, `rawForeign_tape`: on a tape word they are the banks of `modBanks`;
  `modBanks_words`.
* `rawBanks_ppt`: polynomial time.
-/
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1600000
set_option synthInstance.maxSize 4096
namespace QromOT.BatchOT.Grouped.Lattice.Certified.SenderBoot
open Cslib Cslib.Crypto.Protocols.UC.Quantum
open Turing.MultiTapeTM ComputableInPolyTime
open QromOT.BatchOTq QromOT.BatchOT.Grouped.Shape QromOT.BatchOT.Grouped.Lattice.FourWay
open QromOT.BatchOT.Grouped.Lattice.Certified.Seeded
open QromOT.BatchOT.Global.CertifiedNetworkPorts (word)
open QromOT.BatchOT.Global.CertifiedPartyUniform (word_prod length_word tagWord)
open QromOT.BatchOT.CertifiedHash (QueryData queryEncoding addressQuery seededQuery)
open Gate (Bank bankEncoding normBanks)
open SenderCert (localMod foreignMod withMods modBanks)
open LayoutKernel (blockWord blockWord_ppt block_pi)
open FS.Growing

/-! ### Cutting a word into described blocks -/

/-- Cut `w` into consecutive blocks of widths `W d` along `l` and describe each block. -/
def bankWords (W : Purpose → ℕ) (desc : Purpose → List Bool → QueryData) :
    List Purpose → List Bool → Bank
  | [], _ => []
  | d :: l, w => (tagWord (purposeIndex d), desc d (w.take (W d))) :: bankWords W desc l (w.drop (W d))

theorem bankWords_flatten (W : Purpose → ℕ) (desc : Purpose → List Bool → QueryData)
    (blk : Purpose → List Bool) (hb : ∀ d, (blk d).length = W d) :
    ∀ l : List Purpose, bankWords W desc l (l.map blk).flatten =
      l.map fun d => (tagWord (purposeIndex d), desc d (blk d))
  | [] => rfl
  | d :: l => by
    rw [List.map_cons, List.flatten_cons, bankWords, take_append_of (hb d),
      drop_append_of (hb d), bankWords_flatten W desc blk hb l, List.map_cons]

theorem bankWords_ppt {X : Type} {e : X ↪ List Bool} {W : X → Purpose → ℕ}
    {desc : X → Purpose → List Bool → QueryData}
    (hW : ∀ d, ComputableInPolyTime (fun x => W x d) e encUnary)
    (hd : ∀ d (v : X → List Bool), ComputableInPolyTime v e encBits →
      ComputableInPolyTime (fun x => desc x d (v x)) e queryEncoding) :
    ∀ (l : List Purpose) {w : X → List Bool}, ComputableInPolyTime w e encBits →
      ComputableInPolyTime (fun x => bankWords (W x) (desc x) l (w x)) e bankEncoding
  | [], _, _ => const []
  | d :: l, _, hw => by
    have h := ((const (tagWord (purposeIndex d))).prod (hd d _ (bitsTakeWithInput hw (hW d)))).cons'
      (bankWords_ppt hW hd l (bitsDropWithInput hw (hW d)))
    exact h.of_enc_eq fun _ => rfl

/-! ### Coefficient words -/

/-- The coefficient words of a block: `m` blocks of width `fw`, high coefficient first. -/
def coefWords (fw m : ℕ) (v : List Bool) : List (List Bool) :=
  ((List.range m).map fun i => blockWord fw i v).reverse

theorem map_range_eq_ofFn {α : Type} (m : ℕ) (g : ℕ → α) :
    (List.range m).map g = List.ofFn fun i : Fin m => g i := by
  apply List.ext_getElem (by simp)
  intro i _ _
  simp

theorem coefWords_word {w : ℕ} (hw : w ≠ 0) (m : ℕ) (c : Unit → Fin m → Cslib.BinaryField w) :
    coefWords w m (word (TapeCode.coefCode hw m) c) =
      (List.ofFn fun i => List.ofFn (Cslib.BinaryField.equivBits hw (c () i))).reverse := by
  unfold coefWords
  rw [map_range_eq_ofFn]
  congr 1
  refine congrArg List.ofFn (funext fun i => ?_)
  exact block_pi (TapeCode.fieldCode hw) (c ()) i

theorem coefWords_ppt {X : Type} {e : X ↪ List Bool} {fw m : X → ℕ} {v : X → List Bool}
    (hf : ComputableInPolyTime fw e encUnary) (hm : ComputableInPolyTime m e encUnary)
    (hv : ComputableInPolyTime v e encBits) :
    ComputableInPolyTime (fun x => coefWords (fw x) (m x) (v x)) e (encList encBits) := by
  have p := fst e encUnary
  have hb := listTabulate (g := fun x i => blockWord (fw x) i (v x)) hm
    (blockWord_ppt (hf.comp p) (snd e encUnary) (hv.comp p))
  exact (listReverse encBits).comp hb

/-! ### The two banks -/

/-- The descriptor of a local purpose from its block. -/
def localDesc (k m : ℕ) (mods : List (List Bool)) (d : Purpose) (v : List Bool) : QueryData :=
  (((inputCode k d).width, (answerCode k d).width), (localMod mods d, coefWords (fieldWidth k d) m v))

variable (Sid : Type) [Global.Session Sid]

/-- The descriptor of a foreign purpose from its block. -/
def foreignDesc (k m : ℕ) (mods : List (List Bool)) (d : Purpose) (v : List Bool) : QueryData :=
  (((Global.Session.wire (Sid := Sid)).width + (inputCode k d).width, (answerCode k d).width),
    (foreignMod mods d, coefWords (foreignWidth Sid k d) m v))

/-- **The local bank** from the local seed slice. -/
def rawLocal (k Q : ℕ) (mods : List (List Bool)) (w : List Bool) : Bank :=
  bankWords (fun d => degree k Q * fieldWidth k d) (localDesc k (degree k Q) mods)
    TableWords.purposes (seedS k Q w)

/-- **The foreign bank** from the foreign seed slice. -/
def rawForeign (k Q : ℕ) (mods : List (List Bool)) (w : List Bool) : Bank :=
  bankWords (fun d => 2 * Q * foreignWidth Sid k d) (foreignDesc Sid k (2 * Q) mods)
    TableWords.purposes (forS Sid k Q w)

variable {Sid}

theorem seed_flat {k m : ℕ} (s : Seed (polyHashes k) m) :
    word (TapeCode.seedCode k m) s = (TableWords.purposes.map fun d =>
      word (TapeCode.coefCode (fieldWidth_ne k d) m) (s d)).flatten :=
  word_dpi _ _

theorem foreignSeed_flat {k m : ℕ} (s : ForeignSeed (polyForeign Sid k) m) :
    word (TapeCode.foreignSeedCode Sid k m) s = (TableWords.purposes.map fun d =>
      word (TapeCode.coefCode (foreignWidth_ne (Sid := Sid) k d) m) (s d)).flatten :=
  word_dpi _ _

theorem rawLocal_tape {k Q : ℕ} (mods : List (List Bool)) (t : SenderTape Sid k Q) :
    rawLocal k Q mods (tapeWord Sid k Q t) =
      TableWords.bankOf (withMods (localMod mods) (TableWords.localQuery k _ t.seed)) := by
  rw [rawLocal, seedS_tape, seed_flat]
  refine (bankWords_flatten (fun d => degree k Q * fieldWidth k d) (localDesc k (degree k Q) mods)
    (fun d => word (TapeCode.coefCode (fieldWidth_ne k d) (degree k Q)) (t.seed d))
    (fun d => length_word _ _) _).trans ?_
  refine List.map_congr_left fun d _ => ?_
  exact congrArg (fun v => (tagWord (purposeIndex d), (((inputCode k d).width,
    (answerCode k d).width), (localMod mods d, v)))) (coefWords_word (fieldWidth_ne k d) _ (t.seed d))

theorem rawForeign_tape {k Q : ℕ} (mods : List (List Bool)) (t : SenderTape Sid k Q) :
    rawForeign Sid k Q mods (tapeWord Sid k Q t) =
      TableWords.bankOf (withMods (foreignMod mods) (TableWords.foreignQuery Sid k _ t.foreign)) := by
  rw [rawForeign, forS_tape, foreignSeed_flat]
  refine (bankWords_flatten (fun d => 2 * Q * foreignWidth Sid k d) (foreignDesc Sid k (2 * Q) mods)
    (fun d => word (TapeCode.coefCode (foreignWidth_ne (Sid := Sid) k d) (2 * Q)) (t.foreign d))
    (fun d => length_word _ _) _).trans ?_
  refine List.map_congr_left fun d _ => ?_
  exact congrArg (fun v => (tagWord (purposeIndex d), (((Global.Session.wire (Sid := Sid)).width +
    (inputCode k d).width, (answerCode k d).width), (foreignMod mods d, v))))
    (coefWords_word (foreignWidth_ne (Sid := Sid) k d) _ (t.foreign d))

/-- **The stored banks of a tape with given moduli**, from the tape word. -/
theorem modBanks_words {k Q : ℕ} (mods : List (List Bool)) (t : SenderTape Sid k Q) :
    modBanks Sid k mods t =
      normBanks Sid k (rawLocal k Q mods (tapeWord Sid k Q t), rawForeign Sid k Q mods (tapeWord Sid k Q t)) := by
  rw [rawLocal_tape, rawForeign_tape]
  rfl

section PPT
variable {X : Type} {e : X ↪ List Bool} {k Q : X → ℕ} {mods : X → List (List Bool)} {w : X → List Bool}
  (hk : ComputableInPolyTime k e encUnary) (hQ : ComputableInPolyTime Q e encUnary)
  (hm : ComputableInPolyTime mods e (encList encBits)) (hw : ComputableInPolyTime w e encBits)
include hk hQ hm hw

theorem rawLocal_ppt : ComputableInPolyTime (fun x => rawLocal (k x) (Q x) (mods x) (w x)) e
    bankEncoding := by
  have hdeg : ComputableInPolyTime (fun x => degree (k x) (Q x)) e encUnary :=
    (unary_add' (unary_add' (unary_mul' (const 2) hQ) (unary_mul' (const 220) hk))
      (const 388)).of_enc_eq fun x => by rw [degree_eq]
  refine bankWords_ppt (W := fun x d => degree (k x) (Q x) * fieldWidth (k x) d)
    (desc := fun x => localDesc (k x) (degree (k x) (Q x)) (mods x))
    (fun d => unary_mul' hdeg ((fieldWidth_ppt d).comp hk)) (fun d v hv => ?_) _ (seedS_ppt hk hQ hw)
  exact (((inputWidth d).comp hk).prod ((answerWidth d).comp hk)).prod
    ((listGetDWithInput hm (const _) []).prod (coefWords_ppt ((fieldWidth_ppt d).comp hk) hdeg hv))

theorem rawForeign_ppt : ComputableInPolyTime (fun x => rawForeign Sid (k x) (Q x) (mods x) (w x)) e
    bankEncoding := by
  have h2 : ComputableInPolyTime (fun x => 2 * Q x) e encUnary := unary_mul' (const 2) hQ
  refine bankWords_ppt (W := fun x d => 2 * Q x * foreignWidth Sid (k x) d)
    (desc := fun x => foreignDesc Sid (k x) (2 * Q x) (mods x))
    (fun d => unary_mul' h2 ((foreignWidth_ppt (Sid := Sid) d).comp hk)) (fun d v hv => ?_) _
    (forS_ppt Sid hk hQ hw)
  exact ((unary_add' (const _) ((inputWidth d).comp hk)).prod ((answerWidth d).comp hk)).prod
    ((listGetDWithInput hm (const _) []).prod
      (coefWords_ppt ((foreignWidth_ppt (Sid := Sid) d).comp hk) h2 hv))

/-- **The normalized stored banks are polynomial time.** -/
theorem rawBanks_ppt : ComputableInPolyTime (fun x => normBanks Sid (k x)
    (rawLocal (k x) (Q x) (mods x) (w x), rawForeign Sid (k x) (Q x) (mods x) (w x))) e
    (encProd bankEncoding bankEncoding) :=
  (Gate.normBanks_ppt Sid).comp (hk.prod ((rawLocal_ppt hk hQ hm hw).prod (rawForeign_ppt hk hQ hm hw)))

end PPT

end QromOT.BatchOT.Grouped.Lattice.Certified.SenderBoot
