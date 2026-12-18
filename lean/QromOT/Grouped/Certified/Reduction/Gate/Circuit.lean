import QromOT.Grouped.Certified.Reduction.Gate.CircuitAux.Typed

/-! # X4g1: the clean coherent gate family of the caller's oracle

The reduction machines answer every coherent evaluation of the caller by issuing the gates of
one uniform clean XOR circuit family, `GateCircuit Sid` (`CircuitAux/Word.lean`), at the public
parameter `gateParam k sid c c' l l'` (`CircuitAux/Typed.lean`):

* `k` the security parameter, `sid` the target session;
* `c` a local seed of `Seeded.polyHashes k` and `l` the local overlay (patched matrix cells and
  programmed first-packet cells), so that the local table is `overlay l (table (polyHashes k) c)`;
* `c'` a foreign seed of `Seeded.polyForeign Sid k` and `l'` the foreign overlay (programmed
  cache), so that the foreign table is `foreignOverlay l' (foreignTable (polyForeign Sid k) c')`.

**`gateReply_param`**: the reply of the family at this parameter is exactly the caller's oracle
answer `(encoding k).answerAt sid T (typedTableAnswer … G)` of `Seeded/Compile.lean`
(`compile_local`, the gate `xorGate (E.answerAt sid T (g.answer E.answer E.address.dec))`, where
`g.answer … = typedTableAnswer (fun p => E.answer p.2) E.address.dec g.lookup` by definition):
address decode, session test, purpose dispatch over the twelve tags, the seeded polynomial
(`Seeded.polyHashes_eval`, `Seeded.polyForeign_eval`), both overlay layers, the padding of
`answerEmb` to `answerSize k`, and the identity (zero answer) on invalid addresses.

`answerAt_foreign_congr`: only the foreign table's values in foreign sessions matter, so a
global state whose lookup agrees with `foreignOverlay l' (foreignTable …)` away from `sid` gives the same
oracle (used by X4g2 to replace `g.lookup`).

`gateCircuit_bounds`: one pair of polynomials bounds the register (address, scratch, answer)
and the gate count of every member in the length of its encoded parameter.
-/
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1600000
set_option synthInstance.maxSize 4096
namespace QromOT.BatchOT.Grouped.Lattice.Certified.Gate
open Cslib Cslib.Quantum Cslib.Crypto.Protocols.UC.Quantum Cslib.Quantum.CompressedOracle
open QromOT.BatchOTq QromOT.BatchOT.Grouped.Shape QromOT.BatchOT.Grouped.Shape.Encoding
open QromOT.BatchOT.Grouped.Lattice.FourWay QromOT.BatchOT.CertifiedHash
open QromOT.BatchOT.Grouped.Lattice.Certified.Seeded
open QromOT.BatchOT.Global QromOT.BatchOT.Global.CertifiedPartyUniform
open QromOT.BatchOT.Global.CertifiedNetworkPorts QromOT.BatchOT.Global.CertifiedSetupWords
open FS.Seeded FS.Growing

variable {Sid : Type} [Session Sid] [DecidableEq Sid]

/-- The answer of a foreign base table (zero on undecodable addresses): the shape of
`State.answer` at the lookup of a global state. -/
abbrev foreignAnswer (k : ℕ) (G : Base (shape k) Sid) :=
  typedTableAnswer (fun p : Sid × (shape k).Address => (encoding (Sid := Sid) k).answer p.2)
    (encoding (Sid := Sid) k).address.dec G

/-- **Only the foreign sessions of the foreign table are visible.** -/
theorem answerAt_foreign_congr (k : ℕ) (sid : Sid) (T : (shape k).Table)
    {G G' : Base (shape k) Sid} (h : ∀ t, t ≠ sid → ∀ x, G (t, x) = G' (t, x)) :
    (encoding (Sid := Sid) k).answerAt sid T (foreignAnswer k G) =
      (encoding (Sid := Sid) k).answerAt sid T (foreignAnswer k G') := by
  funext u
  unfold answerAt
  cases hd : (encoding (Sid := Sid) k).address.dec u with
  | none => simp only [typedTableAnswer, hd]
  | some p =>
    obtain ⟨t, x⟩ := p
    by_cases ht : t = sid
    · simp only [ht, ↓reduceIte]
    · simp only [ht, ↓reduceIte, typedTableAnswer, hd, h t ht x]

omit [DecidableEq Sid] in
private theorem take_input (k : ℕ) (d : Purpose) (x : (shape k).Input d) :
    (word (inputCode k d) x ++ List.replicate (inputMax k - (inputCode k d).width) false).take
      (inputCode k d).width = word (inputCode k d) x := by
  rw [← length_word (inputCode k d) x, List.take_left]

omit [DecidableEq Sid] in
private theorem take_pair (k : ℕ) (t : Sid) (d : Purpose) (x : (shape k).Input d) :
    (word Session.wire t ++ (word (inputCode k d) x ++
        List.replicate (inputMax k - (inputCode k d).width) false)).take
      ((Session.wire (Sid := Sid)).width + (inputCode k d).width) =
      List.ofFn (pairWord Session.wire.enc (inputCode k d).enc (t, x)) := by
  have hl : (word Session.wire t ++ word (inputCode k d) x).length =
      (Session.wire (Sid := Sid)).width + (inputCode k d).width := by
    rw [List.length_append, length_word, length_word]
  rw [← List.append_assoc, List.take_left' hl]
  change _ = List.ofFn (Fin.append _ _)
  rw [List.ofFn_fin_append]
  rfl

/-- **The gate family computes the caller's oracle.** At the parameter of the seeds and overlays,
the reply on every address word and every answer bit is the oracle answer with the local table
`overlay l (table (polyHashes k) c)` in the target session and the foreign table
`foreignOverlay l' (foreignTable (polyForeign Sid k) c')` in every other session. -/
theorem gateReply_param (k : ℕ) (sid : Sid) {m m' : ℕ} (c : Seed (polyHashes k) m)
    (c' : ForeignSeed (polyForeign Sid k) m') (l : List (Entry k))
    (l' : List (ForeignEntry Sid k)) :
    gateReply Sid (gateParam k sid c c' l l') =
      (encoding (Sid := Sid) k).answerAt sid (overlay l (Seeded.table (polyHashes k) c))
        (foreignAnswer k (foreignOverlay l' (foreignTable (polyForeign Sid k) c'))) := by
  funext u j
  unfold gateReply gateEval answerAt
  dsimp only [gateParam]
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
    have hw : List.ofFn ((addressCode Sid k).enc (t, ⟨d, x⟩)) =
        word (addressCode Sid k) (t, ⟨d, x⟩) := rfl
    have hv : inCode (word (addressCode Sid k)) (word (addressCode Sid k) (t, ⟨d, x⟩)) = true :=
      (inCode_iff _ _).mpr ⟨_, rfl⟩
    dsimp only
    simp only [hw, hv, ↓reduceIte]
    rw [sidPart_word, tagPart_word, drop_address]
    by_cases ht : t = sid
    · subst ht
      simp only [↓reduceIte]
      unfold cellEval
      dsimp only
      rw [lookup_localRows, lookup_localBank]
      unfold overlay
      cases hl : l.dlookup ⟨d, x⟩ with
      | some v => exact getD_ofFn _ j
      | none =>
        simp only [Option.map_none, Option.getD_none, Option.elim_some]
        have h1 : (localQuery k c d).1.1 = (inputCode k d).width := rfl
        have h2 : (localQuery k c d).1.2 = (answerCode k d).width := rfl
        rw [h1, h2, take_input, Seeded.table_apply, polyHashes_eval k m d (c d) x]
        exact (answerEmb_reply k d x (queryEval (localQuery k c d, word (inputCode k d) x)) j).symm
    · have hs : word Session.wire t ≠ word Session.wire sid :=
        fun h => ht ((word Session.wire).injective h)
      simp only [hs, ht, ↓reduceIte]
      unfold cellEval
      dsimp only
      rw [lookup_foreignRows, lookup_foreignBank]
      simp only [typedTableAnswer, foreignOverlay, hd]
      cases hl : l'.dlookup (t, ⟨d, x⟩) with
      | some v => exact getD_ofFn _ j
      | none =>
        simp only [Option.elim_some]
        have h1 : (foreignQuery Sid k c' d).1.1 =
            (Session.wire (Sid := Sid)).width + (inputCode k d).width := rfl
        have h2 : (foreignQuery Sid k c' d).1.2 = (answerCode k d).width := rfl
        rw [h1, h2, take_pair, foreignTable_apply, polyForeign_eval k m' d (c' d) t x]
        exact (answerEmb_reply k d x (queryEval (foreignQuery Sid k c' d,
          List.ofFn (pairWord Session.wire.enc (inputCode k d).enc (t, x)))) j).symm

/-! ### Size -/

omit [DecidableEq Sid] in
/-- **Polynomial register and gate counts.** One pair of polynomials bounds, for every
parameter, the whole register (address, scratch, answer) and the gate count in the length of
the encoded parameter. -/
theorem gateCircuit_bounds (D : GateCircuit Sid) :
    ∃ p q : Polynomial ℕ, ∀ g : GateData,
      gateInput Sid g + D.work g + gateOutput g ≤ p.eval (gateEncoding g).length ∧
        (D.gates g).length ≤ q.eval (gateEncoding g).length :=
  D.bounds

end QromOT.BatchOT.Grouped.Lattice.Certified.Gate
