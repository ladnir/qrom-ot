import QromOT.Grouped.Certified.HonestSlot.WordsAux.Clock

/-! # X5w (ask): which entry a network activation shows, and the clock tick, on words

A network activation at schedule `q` on clock `x` shows the entry `Lazy.ask q x` and moves the clock
to `Lazy.tick q x`. Both depend only on the schedule kind (`sIdx q : Fin 3`) and party bit
(`qBit q`), on the clock tag and on the presence bits of the pairs and choice (`ask_flat`,
`tick_flat`).

* `kKey`, `kResp`, `kThird`, `kLast`: the kinds of the shown entry, as boolean formulas in the
  atoms;
* `wK`, `wR`, `wT`, `wL`: the same on the schedule word, the clock tag word and the option words
  (`ask_words`);
* `tickW`: the tag word after the activation (`tick_words`);
* polynomial time of all of them.
-/
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1600000
set_option synthInstance.maxSize 4096
namespace QromOT.BatchOT.Grouped.Lattice.Certified.HonestCert
open Cslib Cslib.Crypto.Protocols.UC Cslib.Crypto.Protocols.UC.Quantum
open Turing.MultiTapeTM ComputableInPolyTime
open QromOT.BatchOTq QromOT.BatchOT.Grouped.Shape QromOT.BatchOT.Grouped.Shape.Encoding
open QromOT.BatchOT.Grouped.Lattice.FourWay
open QromOT.BatchOT.Grouped.Lattice.Certified.Seeded
open QromOT.BatchOT.Global
open CertifiedNetworkCodecs CertifiedNetworkPorts CertifiedPartyUniform
open Wire (fields)
open PublicRun (Clock)

/-! ### The kinds as boolean formulas -/

/-- The key is shown: the receiver read after the start, or the delivery of the keys. -/
def kKey (s0 s1 qb t0 t1 t2 : Bool) : Bool := s0 && qb && (t1 || t2) || s1 && qb && t0

/-- The response is shown. -/
def kResp (s0 s1 qb t1 t2 t3 : Bool) : Bool := s0 && !qb && (t2 || t3) || s1 && !qb && t1

/-- The correction is shown. -/
def kThird (s0 s1 qb t2 t3 t4 t5 bp : Bool) : Bool :=
  s0 && qb && (t3 || t4 || t5) || s1 && qb && t2 && bp

/-- The payload is shown. -/
def kLast (s0 s1 qb t3 t4 t5 mp : Bool) : Bool := s0 && !qb && (t4 || t5) || s1 && !qb && t3 && mp

section Typed
variable {k : ℕ}

/-- The kind of a schedule: read, deliver, inject. -/
def sIdx : (shape k).Schedule → Fin 3
  | .read _ => 0
  | .deliver _ => 1
  | .inject _ _ => 2

/-- The party bit of a schedule. -/
def qBit : (shape k).Schedule → Bool
  | .read i => decide (i = 1)
  | .deliver i => decide (i = 1)
  | .inject i _ => decide (i = 1)

/-- The shown entry from the flat data. -/
def askOf (s : Fin 3) (qb : Bool) (t : Fin 6) (mp bp : Bool) (σ : (batch k).Choice)
    (M : (batch k).Pairs) : Lazy.Ask (batch k) :=
  if kKey (decide (s = 0)) (decide (s = 1)) qb (decide (t = 0)) (decide (t = 1))
      (decide (t = 2)) then .key
  else if kResp (decide (s = 0)) (decide (s = 1)) qb (decide (t = 1)) (decide (t = 2))
      (decide (t = 3)) then .response
  else if kThird (decide (s = 0)) (decide (s = 1)) qb (decide (t = 2)) (decide (t = 3))
      (decide (t = 4)) (decide (t = 5)) bp then .third σ
  else if kLast (decide (s = 0)) (decide (s = 1)) qb (decide (t = 3)) (decide (t = 4))
      (decide (t = 5)) mp then .last σ M
  else .none

theorem ask_flat (q : (shape k).Schedule) (x : Clock (batch k)) :
    Lazy.ask q x = askOf (sIdx q) (qBit q) (ctag x) (cM x).isSome (cB x).isSome
      ((cB x).getD 0) ((cM x).getD 0) := by
  rcases q with i | i | ⟨i, m⟩
  · fin_cases i <;>
      rcases x with ⟨_ | _, _ | _⟩ | ⟨_ | _, _ | _⟩ | ⟨_ | _, _ | _⟩ | ⟨_ | _, _⟩ | ⟨_, _⟩ | ⟨_, _⟩ <;>
      rfl
  · fin_cases i <;>
      rcases x with ⟨_ | _, _ | _⟩ | ⟨_ | _, _ | _⟩ | ⟨_ | _, _ | _⟩ | ⟨_ | _, _⟩ | ⟨_, _⟩ | ⟨_, _⟩ <;>
      rfl
  · rcases x with ⟨_ | _, _ | _⟩ | ⟨_ | _, _ | _⟩ | ⟨_ | _, _ | _⟩ | ⟨_ | _, _⟩ | ⟨_, _⟩ | ⟨_, _⟩ <;>
      rfl

/-- The clock tag after a network activation. -/
def tickTagOf (s : Fin 3) (qb : Bool) (t : Fin 6) (mp bp : Bool) : Fin 6 :=
  if decide (s = 1) && qb && decide (t = 0) then 1
  else if decide (s = 1) && !qb && decide (t = 1) then 2
  else if decide (s = 1) && qb && decide (t = 2) && bp then 3
  else if decide (s = 1) && !qb && decide (t = 3) && mp then 4
  else if decide (s = 1) && qb && decide (t = 4) then 5
  else t

theorem tick_flat (q : (shape k).Schedule) (x : Clock (batch k)) :
    ctag (Lazy.tick q x) = tickTagOf (sIdx q) (qBit q) (ctag x) (cM x).isSome (cB x).isSome ∧
      cM (Lazy.tick q x) = cM x ∧ cB (Lazy.tick q x) = cB x := by
  rcases q with i | i | ⟨i, m⟩
  · fin_cases i <;>
      rcases x with ⟨_ | _, _ | _⟩ | ⟨_ | _, _ | _⟩ | ⟨_ | _, _ | _⟩ | ⟨_ | _, _⟩ | ⟨_, _⟩ | ⟨_, _⟩ <;>
      exact ⟨rfl, rfl, rfl⟩
  · fin_cases i <;>
      rcases x with ⟨_ | _, _ | _⟩ | ⟨_ | _, _ | _⟩ | ⟨_ | _, _ | _⟩ | ⟨_ | _, _⟩ | ⟨_, _⟩ | ⟨_, _⟩ <;>
      exact ⟨rfl, rfl, rfl⟩
  · rcases x with ⟨_ | _, _ | _⟩ | ⟨_ | _, _ | _⟩ | ⟨_ | _, _ | _⟩ | ⟨_ | _, _⟩ | ⟨_, _⟩ | ⟨_, _⟩ <;>
      exact ⟨rfl, rfl, rfl⟩

end Typed

/-! ### The atoms on words -/

/-- The clock tag word is tag `i`. -/
def tagIs (tw : List Bool) (i : Fin 6) : Bool := decide (tw = tagWord i)

theorem tagIs_word {k : ℕ} (x : Clock (batch k)) (i : Fin 6) :
    tagIs (tagWord (ctag x)) i = decide (ctag x = i) := tagWord_eq6 _ _

theorem schedIs_word {k : ℕ} (j : Fin 3) (q : (shape k).Schedule) :
    NetworkAux.schedIs j (word (Wire.schedule k) q) = decide (sIdx q = j) := by
  cases q with
  | read i => rw [NetworkAux.sched_read, NetworkAux.schedIs_tag]; rfl
  | deliver i => rw [NetworkAux.sched_deliver, NetworkAux.schedIs_tag]; rfl
  | inject i m => rw [NetworkAux.sched_inject, NetworkAux.schedIs_tag]; rfl

theorem schedBit_word {k : ℕ} (q : (shape k).Schedule) :
    NetworkAux.schedBit (word (Wire.schedule k) q) = qBit q := by
  cases q with
  | read i => rw [NetworkAux.sched_read, NetworkAux.schedBit_tag]; rfl
  | deliver i => rw [NetworkAux.sched_deliver, NetworkAux.schedBit_tag]; rfl
  | inject i m => rw [NetworkAux.sched_inject, NetworkAux.schedBit_tag]; rfl

theorem head_memPairs {k : ℕ} (m : Option (batch k).Pairs) :
    (word (State.memPairs k) m).headD false = m.isSome := NetworkAux.opt_head _ m

theorem head_memChoice {k : ℕ} (b : Option (batch k).Choice) :
    (word (State.memChoice k) b).headD false = b.isSome := NetworkAux.opt_head _ b

/-! ### The kinds on words -/

/-- The key is shown (words). -/
def wK (ts tw : List Bool) : Bool :=
  kKey (NetworkAux.schedIs 0 ts) (NetworkAux.schedIs 1 ts) (NetworkAux.schedBit ts)
    (tagIs tw 0) (tagIs tw 1) (tagIs tw 2)

/-- The response is shown (words). -/
def wR (ts tw : List Bool) : Bool :=
  kResp (NetworkAux.schedIs 0 ts) (NetworkAux.schedIs 1 ts) (NetworkAux.schedBit ts)
    (tagIs tw 1) (tagIs tw 2) (tagIs tw 3)

/-- The correction is shown (words; `bo` the choice option word). -/
def wT (ts tw bo : List Bool) : Bool :=
  kThird (NetworkAux.schedIs 0 ts) (NetworkAux.schedIs 1 ts) (NetworkAux.schedBit ts)
    (tagIs tw 2) (tagIs tw 3) (tagIs tw 4) (tagIs tw 5) (bo.headD false)

/-- The payload is shown (words; `mo` the pairs option word). -/
def wL (ts tw mo : List Bool) : Bool :=
  kLast (NetworkAux.schedIs 0 ts) (NetworkAux.schedIs 1 ts) (NetworkAux.schedBit ts)
    (tagIs tw 3) (tagIs tw 4) (tagIs tw 5) (mo.headD false)

/-- **The shown entry on words.** -/
theorem ask_words {k : ℕ} (q : (shape k).Schedule) (x : Clock (batch k)) :
    Lazy.ask q x =
      if wK (word (Wire.schedule k) q) (tagWord (ctag x)) then .key
      else if wR (word (Wire.schedule k) q) (tagWord (ctag x)) then .response
      else if wT (word (Wire.schedule k) q) (tagWord (ctag x)) (word (State.memChoice k) (cB x))
        then .third ((cB x).getD 0)
      else if wL (word (Wire.schedule k) q) (tagWord (ctag x)) (word (State.memPairs k) (cM x))
        then .last ((cB x).getD 0) ((cM x).getD 0)
      else .none := by
  rw [ask_flat, askOf]
  simp only [wK, wR, wT, wL, schedIs_word, schedBit_word, tagIs_word, head_memPairs,
    head_memChoice]

/-- The clock tag word after a network activation. -/
def tickW (ts tw mo bo : List Bool) : List Bool :=
  if NetworkAux.schedIs 1 ts && NetworkAux.schedBit ts && tagIs tw 0 then tagWord (1 : Fin 6)
  else if NetworkAux.schedIs 1 ts && !NetworkAux.schedBit ts && tagIs tw 1 then tagWord (2 : Fin 6)
  else if NetworkAux.schedIs 1 ts && NetworkAux.schedBit ts && tagIs tw 2 && bo.headD false then
    tagWord (3 : Fin 6)
  else if NetworkAux.schedIs 1 ts && !NetworkAux.schedBit ts && tagIs tw 3 && mo.headD false then
    tagWord (4 : Fin 6)
  else if NetworkAux.schedIs 1 ts && NetworkAux.schedBit ts && tagIs tw 4 then tagWord (5 : Fin 6)
  else tw

/-- **The clock after a network activation on words.** -/
theorem tick_words {k : ℕ} (q : (shape k).Schedule) (x : Clock (batch k)) :
    word (clockCode k) (Lazy.tick q x) =
      clkMake (tickW (word (Wire.schedule k) q) (tagWord (ctag x)) (word (State.memPairs k) (cM x))
        (word (State.memChoice k) (cB x))) (word (State.memPairs k) (cM x))
        (word (State.memChoice k) (cB x)) := by
  obtain ⟨ht, hm, hb⟩ := tick_flat q x
  have htag : tickW (word (Wire.schedule k) q) (tagWord (ctag x)) (word (State.memPairs k) (cM x))
      (word (State.memChoice k) (cB x)) =
      tagWord (tickTagOf (sIdx q) (qBit q) (ctag x) (cM x).isSome (cB x).isSome) := by
    rw [tickW, schedIs_word, schedBit_word, tagIs_word, tagIs_word, tagIs_word, tagIs_word,
      tagIs_word, head_memPairs, head_memChoice, tickTagOf]
    split_ifs <;> rfl
  rw [clock_word, ht, hm, hb, htag]

/-! ### Polynomial time -/

section Lift
variable {X : Type} {enc : X ↪ List Bool} {ts tw : X → List Bool}
  (hs : ComputableInPolyTime ts enc encBits) (ht : ComputableInPolyTime tw enc encBits)

include hs in
theorem schedIs_ppt (j : Fin 3) :
    ComputableInPolyTime (fun x => NetworkAux.schedIs j (ts x)) enc encBool :=
  decide_eq' (bitsTakeWithInput hs (const 2)) (const (tagWord j))

include hs in
theorem schedBit_ppt : ComputableInPolyTime (fun x => NetworkAux.schedBit (ts x)) enc encBool :=
  bitsGetDWithInput hs (const 2) false

include ht in
theorem tagIs_ppt (i : Fin 6) : ComputableInPolyTime (fun x => tagIs (tw x) i) enc encBool :=
  decide_eq' ht (const (tagWord i))

include hs ht

theorem wK_ppt : ComputableInPolyTime (fun x => wK (ts x) (tw x)) enc encBool :=
  (((schedIs_ppt hs 0).bool_and' (schedBit_ppt hs)).bool_and'
    ((tagIs_ppt ht 1).bool_or' (tagIs_ppt ht 2))).bool_or'
    (((schedIs_ppt hs 1).bool_and' (schedBit_ppt hs)).bool_and' (tagIs_ppt ht 0))

theorem wR_ppt : ComputableInPolyTime (fun x => wR (ts x) (tw x)) enc encBool :=
  (((schedIs_ppt hs 0).bool_and' (bool_not.comp (schedBit_ppt hs))).bool_and'
    ((tagIs_ppt ht 2).bool_or' (tagIs_ppt ht 3))).bool_or'
    (((schedIs_ppt hs 1).bool_and' (bool_not.comp (schedBit_ppt hs))).bool_and' (tagIs_ppt ht 1))

theorem wT_ppt {bo : X → List Bool} (hb : ComputableInPolyTime bo enc encBits) :
    ComputableInPolyTime (fun x => wT (ts x) (tw x) (bo x)) enc encBool := by
  have hh : ComputableInPolyTime (fun x => (bo x).headD false) enc encBool := (headD false).comp hb
  exact (((schedIs_ppt hs 0).bool_and' (schedBit_ppt hs)).bool_and'
    (((tagIs_ppt ht 3).bool_or' (tagIs_ppt ht 4)).bool_or' (tagIs_ppt ht 5))).bool_or'
    ((((schedIs_ppt hs 1).bool_and' (schedBit_ppt hs)).bool_and' (tagIs_ppt ht 2)).bool_and' hh)

theorem wL_ppt {mo : X → List Bool} (hm : ComputableInPolyTime mo enc encBits) :
    ComputableInPolyTime (fun x => wL (ts x) (tw x) (mo x)) enc encBool := by
  have hh : ComputableInPolyTime (fun x => (mo x).headD false) enc encBool := (headD false).comp hm
  exact (((schedIs_ppt hs 0).bool_and' (bool_not.comp (schedBit_ppt hs))).bool_and'
    ((tagIs_ppt ht 4).bool_or' (tagIs_ppt ht 5))).bool_or'
    ((((schedIs_ppt hs 1).bool_and' (bool_not.comp (schedBit_ppt hs))).bool_and'
      (tagIs_ppt ht 3)).bool_and' hh)

theorem tickW_ppt {mo bo : X → List Bool} (hm : ComputableInPolyTime mo enc encBits)
    (hb : ComputableInPolyTime bo enc encBits) :
    ComputableInPolyTime (fun x => tickW (ts x) (tw x) (mo x) (bo x)) enc encBits := by
  have hmh : ComputableInPolyTime (fun x => (mo x).headD false) enc encBool := (headD false).comp hm
  have hbh : ComputableInPolyTime (fun x => (bo x).headD false) enc encBool := (headD false).comp hb
  have s1 := schedIs_ppt hs 1
  have qb := schedBit_ppt hs
  have nq := bool_not.comp qb
  exact ((s1.bool_and' qb).bool_and' (tagIs_ppt ht 0)).ite (const _)
    (((s1.bool_and' nq).bool_and' (tagIs_ppt ht 1)).ite (const _)
      ((((s1.bool_and' qb).bool_and' (tagIs_ppt ht 2)).bool_and' hbh).ite (const _)
        ((((s1.bool_and' nq).bool_and' (tagIs_ppt ht 3)).bool_and' hmh).ite (const _)
          (((s1.bool_and' qb).bool_and' (tagIs_ppt ht 4)).ite (const _) ht))))

end Lift

end QromOT.BatchOT.Grouped.Lattice.Certified.HonestCert
