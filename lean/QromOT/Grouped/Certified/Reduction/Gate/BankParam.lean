import QromOT.Grouped.Certified.Reduction.Gate.BankParamAux.Time
import QromOT.Grouped.Certified.Reduction.Gate.Spike

/-! # R-S (banks): the gate parameter of arbitrary well-formed stored banks

Audit 4, fix (b): the reduction machines store the descriptor banks as plain words and issue the
gate at `viewParam sid a rows`, whose banks are the stored `a.loc`, `a.for`. X4g1's
`gateReply_param` covers the banks of typed seeds only. Here it is generalized to every
**well-formed** pair of banks (`WellFormed Sid k loc for`, `BankParamAux/Check.lean`: tags,
widths and word lengths checked against `k`, the modulus value not checked):

* **`gateReply_bank`**: the reply of the family at `((k, sid), ((loc, localRows k sid l),
  (for, foreignRows k l')))` is the caller's oracle answer with the local table
  `overlay l (bankTable k loc)` in the target session and the foreign table
  `foreignOverlay l' (bankBase k for)` in every other session.
* **`gateReply_view`**: for a table view `a` with well-formed banks, the reply at
  `viewParam sid a (foreignRows a.k l')` answers the target session from `a.table` and the
  other sessions from `foreignOverlay l' a.base`.

The only width used is the answer width: the gate cuts the descriptor's reply to `q.1.2` and
reads it up to `answerSize k`, the table pads it to `q.1.2` and reads it up to the answer
width; both agree when `q.1.2` is the answer width (`cell_getD`). The input parts agree for
every bank (both are the input word followed by the same zero padding).

At typed seeds `gateReply_bank` is `gateReply_param` (`wellFormed_seeds`, `bankTable_local`,
`bankBase_foreign`).
-/
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1600000
set_option synthInstance.maxSize 4096
namespace QromOT.BatchOT.Grouped.Lattice.Certified.Gate
open Cslib Cslib.Quantum Cslib.Crypto.Protocols.UC Cslib.Crypto.Protocols.UC.Quantum
open Cslib.Quantum.CompressedOracle
open QromOT.BatchOTq QromOT.BatchOT.Grouped.Shape QromOT.BatchOT.Grouped.Shape.Encoding
open QromOT.BatchOT.Grouped.Lattice.FourWay QromOT.BatchOT.CertifiedHash
open QromOT.BatchOT.Grouped.Lattice.Certified.Seeded
open QromOT.BatchOT.Global QromOT.BatchOT.Global.CertifiedPartyUniform
open QromOT.BatchOT.Global.CertifiedNetworkPorts QromOT.BatchOT.Global.CertifiedSetupWords
open FS.Seeded FS.Growing

/-! ### Word lemmas -/

theorem padWord_getD (n : ℕ) (l : List Bool) (j : ℕ) :
    (TableWords.padWord n l).getD j false = (l.take n).getD j false := by
  rw [TableWords.padWord, List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD,
    List.getElem?_take, List.getElem?_take]
  by_cases hj : j < n
  · simp only [hj, ↓reduceIte, List.getElem?_append]
    by_cases hl : j < l.length
    · simp [hl]
    · simp [hl, List.getElem?_replicate]
  · simp [hj]

/-- **One bank cell, gate against table.** If every descriptor under the tag has answer width
`aw`, the gate's cut reply and the table's padded reply have the same bits. -/
theorem cell_getD (o : Option QueryData) (X : List Bool) (aw : ℕ)
    (ho : ∀ q, o = some q → q.1.2 = aw) (j : ℕ) :
    ((o.elim [] fun q => (queryEval (q, X.take q.1.1)).take q.1.2).getD j false) =
      ((TableWords.padWord (o.getD TableWords.nullQuery).1.2
        (queryEval (o.getD TableWords.nullQuery, X.take (o.getD TableWords.nullQuery).1.1))).take
          aw).getD j false := by
  cases o with
  | none => simp [TableWords.padWord, TableWords.nullQuery]
  | some q =>
    have hq := ho q rfl
    simp only [Option.elim_some, Option.getD_some]
    rw [hq]
    have hlen : (TableWords.padWord aw (queryEval (q, X.take q.1.1))).length ≤ aw := by
      simp [TableWords.padWord]
    rw [List.take_of_length_le hlen, padWord_getD]

theorem drop_fetch (k : ℕ) (d : Purpose) (x : (shape k).Input d) :
    (fetchWord k ⟨d, x⟩).drop (BitCode.tagWidth 12) =
      word (inputCode k d) x ++ List.replicate (inputMax k - (inputCode k d).width) false := by
  rw [fetchWord_eq, List.append_assoc, List.drop_left' (length_tagWord _)]

/-- The seeded cell word of a bank on a fetch word. -/
theorem seedWord_fetch (k : ℕ) (B : Bank) (d : Purpose) (x : (shape k).Input d) :
    TableWords.seedWord (B, fetchWord k ⟨d, x⟩) =
      TableWords.padWord ((B.lookup (tagWord (purposeIndex d))).getD TableWords.nullQuery).1.2
        (queryEval ((B.lookup (tagWord (purposeIndex d))).getD TableWords.nullQuery,
          (word (inputCode k d) x ++ List.replicate (inputMax k - (inputCode k d).width) false).take
            ((B.lookup (tagWord (purposeIndex d))).getD TableWords.nullQuery).1.1)) := by
  rw [TableWords.seedWord, TableWords.bankQuery]
  dsimp only
  rw [TableWords.tagKey_fetch, drop_fetch]

variable {Sid : Type} [Session Sid]

/-- The seeded cell word of a bank on a foreign word. -/
theorem seedWord_foreign (k : ℕ) (B : Bank) (t : Sid) (d : Purpose) (x : (shape k).Input d) :
    TableWords.seedWord (B, TableWords.foreignWord k (t, ⟨d, x⟩)) =
      TableWords.padWord ((B.lookup (tagWord (purposeIndex d))).getD TableWords.nullQuery).1.2
        (queryEval ((B.lookup (tagWord (purposeIndex d))).getD TableWords.nullQuery,
          (word Session.wire t ++ (word (inputCode k d) x ++
            List.replicate (inputMax k - (inputCode k d).width) false)).take
            ((B.lookup (tagWord (purposeIndex d))).getD TableWords.nullQuery).1.1)) := by
  rw [TableWords.seedWord, TableWords.bankQuery]
  dsimp only
  rw [TableWords.tagKey, TableWords.foreignWord, List.take_left' (length_tagWord _),
    List.drop_left' (length_tagWord _), drop_fetch]

/-! ### The gate on well-formed banks -/

variable [DecidableEq Sid]

/-- **The gate family computes the caller's oracle on well-formed stored banks.** -/
theorem gateReply_bank (k : ℕ) (sid : Sid) (loc fb : Bank) (hw : WellFormed Sid k loc fb = true)
    (l : List (Entry k)) (l' : List (ForeignEntry Sid k)) :
    gateReply Sid ((k, word Session.wire sid), ((loc, localRows k sid l), (fb, foreignRows k l'))) =
      (encoding (Sid := Sid) k).answerAt sid (overlay l (TableWords.bankTable k loc))
        (foreignAnswer k (foreignOverlay l' (TableWords.bankBase k fb))) := by
  funext u j
  unfold gateReply gateEval answerAt
  cases hd : (encoding (Sid := Sid) k).address.dec u with
  | none =>
    have hd' : (addressCode Sid k).dec u = none := hd
    have hv : inCode (word (addressCode Sid k)) (List.ofFn u) = false := by
      rcases hb : inCode (word (addressCode Sid k)) (List.ofFn u) with _ | _
      · rfl
      · obtain ⟨p, hp⟩ := (inCode_iff _ _).mp hb
        have : (addressCode Sid k).enc p = u := List.ofFn_injective hp
        rw [← this, BitCode.dec_enc] at hd'
        exact absurd hd' (by simp)
    simp [hv, typedTableAnswer, hd]
  | some p =>
    obtain ⟨t, d, x⟩ := p
    have hu : (addressCode Sid k).enc (t, ⟨d, x⟩) = u := (BitCode.dec_eq_some_iff _ u _).mp hd
    subst hu
    have hw' : List.ofFn ((addressCode Sid k).enc (t, ⟨d, x⟩)) =
        word (addressCode Sid k) (t, ⟨d, x⟩) := rfl
    have hv : inCode (word (addressCode Sid k)) (word (addressCode Sid k) (t, ⟨d, x⟩)) = true :=
      (inCode_iff _ _).mpr ⟨_, rfl⟩
    dsimp only
    simp only [hw', hv, ↓reduceIte]
    rw [sidPart_word, tagPart_word, drop_address]
    by_cases ht : t = sid
    · subst ht
      simp only [↓reduceIte]
      unfold cellEval
      dsimp only
      rw [lookup_localRows]
      unfold overlay
      cases hl : l.dlookup ⟨d, x⟩ with
      | some v => exact getD_ofFn _ j
      | none =>
        simp only [Option.map_none, Option.getD_none]
        rw [show TableWords.bankTable k loc ⟨d, x⟩ = (coords k d).reply fun i =>
            (TableWords.seedWord (loc, fetchWord k ⟨d, x⟩)).getD i.val false from rfl]
        refine (cell_getD _ _ _ (wellFormed_local hw d) j).trans ?_
        rw [← seedWord_fetch]
        exact (answerEmb_reply k d x _ j).symm
    · have hs : word Session.wire t ≠ word Session.wire sid :=
        fun h => ht ((word Session.wire).injective h)
      simp only [hs, ht, ↓reduceIte]
      unfold cellEval
      dsimp only
      rw [lookup_foreignRows]
      simp only [typedTableAnswer, foreignOverlay, hd]
      cases hl : l'.dlookup (t, ⟨d, x⟩) with
      | some v => exact getD_ofFn _ j
      | none =>
        simp only [Option.map_none, Option.getD_none]
        rw [show TableWords.bankBase k fb (t, ⟨d, x⟩) = (coords k d).reply fun i =>
            (TableWords.seedWord (fb, TableWords.foreignWord k (t, ⟨d, x⟩))).getD i.val false
            from rfl]
        refine (cell_getD _ _ _ (wellFormed_foreign hw d) j).trans ?_
        rw [← seedWord_foreign]
        exact (answerEmb_reply k d x _ j).symm

/-- **The gate of a table view with well-formed banks** answers the target session from the
view's table and every other session from the foreign overlay on the view's foreign base. -/
theorem gateReply_view (sid : Sid) (a : TableView Sid) (hw : WellFormed Sid a.k a.loc a.for = true)
    (l' : List (ForeignEntry Sid a.k)) :
    gateReply Sid (viewParam sid a (foreignRows a.k l')) =
      (encoding (Sid := Sid) a.k).answerAt sid a.table
        (foreignAnswer a.k (foreignOverlay l' a.base)) := by
  rw [view_table]
  exact gateReply_bank a.k sid a.loc a.for hw (a.cache ++ a.patch) l'

/-- At typed seeds, `gateReply_bank` is X4g1's `gateReply_param`. -/
example (k : ℕ) (sid : Sid) {m m' : ℕ} (c : Seed (polyHashes k) m)
    (c' : ForeignSeed (polyForeign Sid k) m') (l : List (Entry k))
    (l' : List (ForeignEntry Sid k)) :
    gateReply Sid (gateParam k sid c c' l l') =
      (encoding (Sid := Sid) k).answerAt sid (overlay l (Seeded.table (polyHashes k) c))
        (foreignAnswer k (foreignOverlay l' (foreignTable (polyForeign Sid k) c'))) := by
  rw [← TableWords.bankTable_local, ← TableWords.bankBase_foreign]
  exact gateReply_bank k sid _ _ (wellFormed_seeds k c c') l l'

end QromOT.BatchOT.Grouped.Lattice.Certified.Gate
