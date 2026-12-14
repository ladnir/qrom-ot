import EchoOT.BatchOT.Global.M6SimQPTExplicitResponseFirst

/-! # The adaptive second receiver response read batch -/

noncomputable section
set_option backward.isDefEq.respectTransparency false
namespace EchoOT.BatchOT.Global.M6SimQPTExplicit

open Cslib Cslib.Quantum Cslib.Probability Cslib.Crypto.Protocols.UC.Quantum
open EchoOT.BatchOTq Compact Receiver.HiddenSpike M6NetworkCodecs M6NetworkPorts
open M6HonestQPTAddrWord M6HonestQPTSender M6HonestQPTField M6HonestQPTOrder M6HonestQPTReadWord
open M6HonestQPTFirst (LocalWidths readLocal readLocal_exact readLocal_lift)
open M6HonestQPTFrame (FieldWidths)
open M6HonestQPTState (TapeFields rows)
open M6HonestQPTRecord (keyWord entry)
open M6HonestQPTSparse (Entry table)
open M6HonestQPTTags (CheckIndex expansion columnAgg columnAgg_exact columnAgg_lift)
open Turing.MultiTapeTM ComputableInPolyTime

variable {Sid : Type} [Session Sid] {F : ℕ → Params} {D : ∀ k, Fields (F k)} {T : ∀ k, TapeFields (F k)}
  (sid : Sid) (R : ReadFields F sid) (A : Algebra F D) (B : Crypto F D T) (I : CheckIndex F D)

def checkLabel (k j : ℕ) (seed labels : List Bool) (hist : List (List Bool)) : List Bool :=
  columnAgg A B I k j (readLocal sid R k hist (expansion (F k) seed)) labels

theorem checkLabel_exact (k : ℕ) (j : (F k).Check) (ρ : (F k).Seed) (r : (F k).Row → (F k).L)
    (t : List (Entry (F k))) :
    checkLabel sid R A B I k ((D k).checks j).val (word (F k).seedCode ρ)
      (word (rows (F k) (F k).labCode) r) (t.map (entry sid)) =
      word (F k).labCode (xj r (table (R.fallback k) t) ρ j) := by
  unfold checkLabel
  rw [show expansion (F k) (word (F k).seedCode ρ) = addrWord (⟨.checkExp,ρ⟩ : (F k).Addr) from addr_exact _ _ _,
    readLocal_exact,columnAgg_exact]
  rfl

def checkAddress (k j : ℕ) (salt seed labels : List Bool) (hist : List (List Bool)) : List Bool :=
  let x := checkLabel sid R A B I k j seed labels hist
  addr (F k) .bit (salt ++ seed ++ I.run k j ++ A.parity.run (k,x) ++ x)

theorem checkAddress_exact (k : ℕ) (j : (F k).Check) (η : (F k).Salt) (ρ : (F k).Seed)
    (r : (F k).Row → (F k).L) (t : List (Entry (F k))) :
    checkAddress sid R A B I k ((D k).checks j).val (word (F k).saltCode η) (word (F k).seedCode ρ)
      (word (rows (F k) (F k).labCode) r) (t.map (entry sid)) =
      let x := xj r (table (R.fallback k) t) ρ j
      addrWord (⟨.bit,(η,ρ,j,(F k).π x,x)⟩ : (F k).Addr) := by
  simp only [checkAddress,checkLabel_exact,I.exact,A.parity.exact]
  exact tag_exact η ρ j _ _

variable {X : Type} {i : X ↪ List Bool} {k j : X → ℕ} {salt seed labels keys : X → List Bool}
    {hist : X → List (List Bool)} (w : FieldWidths F D T) (wa : LocalWidths F)

include w wa in
theorem checkLabel_ppt
    (hk : ComputableInPolyTime k i encUnary) (hj : ComputableInPolyTime j i encUnary)
    (hs : ComputableInPolyTime seed i encBits) (hl : ComputableInPolyTime labels i encBits)
    (ht : ComputableInPolyTime hist i (encList encBits)) :
    ComputableInPolyTime (fun x => checkLabel sid R A B I (k x) (j x) (seed x) (labels x) (hist x)) i encBits :=
  columnAgg_lift A B I w hk hj (readLocal_lift sid R hk ht (addr_lift .checkExp wa hk hs)) hl

include w wa in
theorem checkAddress_ppt
    (hk : ComputableInPolyTime k i encUnary) (hj : ComputableInPolyTime j i encUnary)
    (he : ComputableInPolyTime salt i encBits) (hs : ComputableInPolyTime seed i encBits)
    (hl : ComputableInPolyTime labels i encBits) (ht : ComputableInPolyTime hist i (encList encBits)) :
    ComputableInPolyTime (fun x => checkAddress sid R A B I (k x) (j x) (salt x) (seed x) (labels x) (hist x))
      i encBits := by
  have hx := checkLabel_ppt sid R A B I w wa hk hj hs hl ht
  exact addr_lift .bit wa hk (bitsAppend (bitsAppend (bitsAppend (bitsAppend he hs)
    (I.ppt.comp (hk.prod hj))) (A.parity.lift hk hx)) hx)

def secondResponseAddresses (k : ℕ) (keys salt seed labels : List Bool) (hist : List (List Bool)) :
    List (List Bool) :=
  let rows := List.range (Fintype.card (F k).Row)
  let checks := List.range (Fintype.card (F k).Check)
  physicalBatch sid (GlobalLayout.addressBits (F k) Sid)
    ((rows.map fun j => fAddr sid R A B k j keys [false] hist) ++
      (rows.map fun j => fAddr sid R A B k j keys [true] hist) ++
      (checks.map fun j => checkAddress sid R A B I k j salt seed labels hist))

include w wa in
theorem secondResponseAddresses_ppt
    (hk : ComputableInPolyTime k i encUnary) (hx : ComputableInPolyTime keys i encBits)
    (he : ComputableInPolyTime salt i encBits) (hs : ComputableInPolyTime seed i encBits)
    (hl : ComputableInPolyTime labels i encBits) (ht : ComputableInPolyTime hist i (encList encBits)) :
    ComputableInPolyTime (fun x => secondResponseAddresses sid R A B I (k x) (keys x) (salt x) (seed x)
      (labels x) (hist x)) i (encList encBits) := by
  let p := fst i encUnary
  let j := snd i encUnary
  let rr := ComputableInPolyTime.range.comp (w.rows.comp hk)
  have hf (b : Bool) := mapWithInput rr (f := fun a j => fAddr sid R A B (k a) j (keys a) [b] (hist a))
    (fAddr_lift sid R A B w wa (hk.comp p) j (hx.comp p) (const [b]) (ht.comp p))
  have ht' := mapWithInput (ComputableInPolyTime.range.comp (w.checks.comp hk))
    (f := fun x j => checkAddress sid R A B I (k x) j (salt x) (seed x) (labels x) (hist x))
    (checkAddress_ppt sid R A B I w wa (hk.comp p) j (he.comp p) (hs.comp p) (hl.comp p) (ht.comp p))
  let append := listAppend encBits
  exact physicalBatch_lift sid (R.addressWidth.comp hk) (append.comp ((append.comp ((hf false).prod (hf true))).prod ht'))

theorem secondResponseAddresses_exact (k : ℕ) (K : (F k).Flight1) (η : (F k).Salt) (ρ : (F k).Seed)
    (r : (F k).Row → (F k).L) (t : List (Entry (F k))) :
    secondResponseAddresses sid R A B I k (word (flight1Code (F k)) K) (word (F k).saltCode η)
      (word (F k).seedCode ρ) (word (rows (F k) (F k).labCode) r) (t.map (entry sid)) =
    (readOrder (packetReads₂ K (table (R.fallback k) t) ∪
      receiverTagCells r η ρ (table (R.fallback k) t))).map (keyWord sid) := by
  let bank := table (R.fallback k) t
  let IX := (D k).checks
  let ff (p : (F k).Row × ZMod 2) : (F k).Addr :=
    ⟨.addrF,(p.1,p.2,openedPoint (F k) K bank p.1 p.2)⟩
  let tg (j : (F k).Check) : (F k).Addr :=
    let x := xj r bank ρ j
    ⟨.bit,(η,ρ,j,(F k).π x,x)⟩
  let rs := List.finRange (Fintype.card (F k).Row)
  let cs := List.finRange (Fintype.card (F k).Check)
  let xs := rs.map (fun j => ff ((F k).rowEnum.symm j,0)) ++
    rs.map (fun j => ff ((F k).rowEnum.symm j,1)) ++ cs.map (fun j => tg (IX.symm j))
  have ht : (cs.map fun j => tg (IX.symm j)).toFinset = receiverTagCells r η ρ bank := by
    ext z
    simp only [List.mem_toFinset,List.mem_map,cs,List.mem_finRange,true_and,
      receiverTagCells,Finset.mem_image,Finset.mem_univ]
    exact ⟨fun ⟨j,h⟩ => ⟨IX.symm j,h⟩,fun ⟨j,h⟩ => ⟨IX j,by simpa only [Equiv.symm_apply_apply] using h⟩⟩
  have hf : (rs.map (fun j => ff ((F k).rowEnum.symm j,0)) ++
      rs.map (fun j => ff ((F k).rowEnum.symm j,1))).toFinset = packetReads₂ K bank :=
    dualSet (F k).rowEnum ff
  have hx : xs.toFinset = packetReads₂ K bank ∪ receiverTagCells r η ρ bank := by
    rw [show xs.toFinset = (rs.map (fun j => ff ((F k).rowEnum.symm j,0)) ++
      rs.map (fun j => ff ((F k).rowEnum.symm j,1))).toFinset ∪
      (cs.map (fun j => tg (IX.symm j))).toFinset from List.toFinset_append]
    rw [hf,ht]
  unfold secondResponseAddresses
  dsimp only
  rw [range_map,range_map,range_map,← hx,← physicalBatch_exact]
  congr 1
  simp only [xs,rs,cs,List.map_append,List.map_map,Function.comp_def,List.append_assoc]
  have he (b : ZMod 2) :
      (rs.map fun j => fAddr sid R A B k j.val (word (flight1Code (F k)) K)
        (word zmod2Code b) (t.map (entry sid))) =
      (rs.map fun j => addrWord (ff ((F k).rowEnum.symm j,b))) := by
    apply List.map_congr_left
    intro j _
    simpa only [Equiv.apply_symm_apply,ff,bank] using fAddr_exact sid R A B k K ((F k).rowEnum.symm j) b t
  rw [← show word zmod2Code 0 = [false] by decide,
    ← show word zmod2Code 1 = [true] by decide, he 0,he 1]
  congr 2
  apply List.map_congr_left
  intro j _
  simpa only [IX,Equiv.apply_symm_apply,tg,bank] using checkAddress_exact sid R A B I k (IX.symm j) η ρ r t
end EchoOT.BatchOT.Global.M6SimQPTExplicit
