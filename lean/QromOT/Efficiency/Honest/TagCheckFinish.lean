import QromOT.Efficiency.Honest.TagCheckBatch

/-! Evaluate the actual range and tag checks over the packed sparse transcript. -/

noncomputable section
set_option backward.isDefEq.respectTransparency false
namespace QromOT.BatchOT.Global.HonestQPTTags

open Cslib Cslib.Quantum Cslib.Probability Cslib.Crypto.Protocols.UC.Quantum
open QromOT.BatchOT QromOT.BatchOTq CertifiedNetworkPorts CertifiedNetworkCodecs HonestQPTState ReceiverHonestProgram
open HonestQPTField HonestQPTReadWord HonestQPTAddrWord HonestQPTRecord HonestQPTSparse HonestQPTOrder
open HonestQPTFirst (LocalWidths readLocal readLocal_exact)
open HonestQPTFrame (FieldWidths tapeRow slice)
open Turing.MultiTapeTM

variable {F : ℕ → Params} {Sid : Type} [Session Sid]
  {D : ∀ k, Fields (F k)} {T : ∀ k, TapeFields (F k)}

def tagVector (P : Params) (D : Fields P) : BitCode (P.Check → ZMod 2 → ZMod 2) :=
  ((zmod2Code.pi 2).pi (Fintype.card P.Check)).transfer
    (Equiv.arrowCongr D.checks (Equiv.refl _))

def tagAt (tags bit : Word) (j : ℕ) : Word :=
  CertifiedFixedCodec.selectPair 1 (slice tags (j*2) 2) (branch bit)

theorem tagAt_exact (P : Params) (D : Fields P) (tags : P.Check → ZMod 2 → ZMod 2)
    (j : P.Check) (b : ZMod 2) :
    tagAt (word (tagVector P D) tags) (word zmod2Code b) (D.checks j).val = word zmod2Code (tags j b) := by
  have h := CertifiedFixedCodec.slice_vector (zmod2Code.pi 2) (fun i => tags (D.checks.symm i)) (D.checks j)
  have he : slice (word (tagVector P D) tags) ((D.checks j).val*2) 2 = word (zmod2Code.pi 2) (tags j) := by
    exact h.trans (congrArg (fun i => word (zmod2Code.pi 2) (tags i)) (Equiv.symm_apply_apply _ _))
  rw [tagAt,he,branch_word]
  exact CertifiedFixedCodec.selectPair_word zmod2Code (tags j) b

def checkItem (sid : Sid) (R : ReadFields F sid) (A : Algebra F D) (B : Crypto F D T) (I : CheckIndex F D)
    (k j : ℕ) (salt seed exp labels tags : Word) (hist : List Word) : Bool :=
  let bit := A.parity.run (k,columnAgg A B I k j exp labels)
  checkBit B k (tagAt tags bit j)
    (readLocal sid R k hist (receiverTagAddr A B I k j salt seed exp labels))

theorem checkItem_exact (sid : Sid) (R : ReadFields F sid) (A : Algebra F D) (B : Crypto F D T)
    (I : CheckIndex F D) (k : ℕ) (j : (F k).Check) (r : RecvCoins (F k)) (f4 : (F k).Flight4)
    (t : List (Entry (F k))) :
    let bank := table (R.fallback k) t
    let labels := Receiver.labels bank r r.ρ f4.1
    let x := mix (bank.columns r.ρ j) labels
    checkItem sid R A B I k ((D k).checks j).val (word (F k).saltCode f4.1.1) (word (F k).seedCode r.ρ)
      (mainWord (F k) .checkExp (bank ⟨.checkExp,r.ρ⟩)) (word (rows (F k) (F k).labCode) labels)
      (word (tagVector (F k) (D k)) f4.2) (t.map (entry sid)) =
      decide (f4.2 j ((F k).π x) = bank.bit f4.1.1 r.ρ j ((F k).π x) x) := by
  dsimp only [checkItem]
  erw [columnAgg_exact, A.parity.exact,tagAt_exact,receiverTagAddr_exact,readLocal_exact,checkBit_exact]
  rfl

def formatOK (B : Crypto F D T) (k : ℕ) (packet : Word) : Bool :=
  (List.range (Fintype.card (F k).Row)).all (fun i => B.format.run (k,packetCt (F k) packet i))

theorem formatOK_exact (B : Crypto F D T) (k : ℕ) (pkt : (F k).Packet) :
    formatOK B k (word (packetCode (F k)) pkt) =
      decide (∀ i, (F k).formatValid (pkt.2.2.2 i) = true) := by
  apply Bool.eq_iff_iff.mpr
  rw [formatOK,List.all_eq_true,decide_eq_true_eq]
  constructor
  · intro h i
    have hi := h ((F k).rowEnum i).val (List.mem_range.mpr ((F k).rowEnum i).isLt)
    simpa only [packetCt_exact,B.format_exact] using hi
  · intro h i hi
    let j := (F k).rowEnum.symm ⟨i,List.mem_range.mp hi⟩
    have he : ((F k).rowEnum j).val = i := congrArg Fin.val (Equiv.apply_symm_apply _ _)
    rw [← he,packetCt_exact,B.format_exact]
    exact h j

def tagsOK (sid : Sid) (R : ReadFields F sid) (A : Algebra F D) (B : Crypto F D T)
    (I : CheckIndex F D) (k : ℕ) (salt seed exp labels tags : Word) (hist : List Word) : Bool :=
  (List.range (Fintype.card (F k).Check)).all (fun j => checkItem sid R A B I k j salt seed exp labels tags hist)

theorem tagsOK_exact (sid : Sid) (R : ReadFields F sid) (A : Algebra F D) (B : Crypto F D T)
    (I : CheckIndex F D) (k : ℕ) (r : RecvCoins (F k)) (f4 : (F k).Flight4) (t : List (Entry (F k))) :
    let bank := table (R.fallback k) t
    let labels := Receiver.labels bank r r.ρ f4.1
    tagsOK sid R A B I k (word (F k).saltCode f4.1.1) (word (F k).seedCode r.ρ)
      (mainWord (F k) .checkExp (bank ⟨.checkExp,r.ρ⟩)) (word (rows (F k) (F k).labCode) labels)
      (word (tagVector (F k) (D k)) f4.2) (t.map (entry sid)) =
      Receiver.checksPass bank r r.ρ f4 := by
  dsimp only [tagsOK,Receiver.checksPass]
  apply Bool.eq_iff_iff.mpr
  rw [List.all_eq_true,decide_eq_true_eq]
  constructor
  · intro h j
    have hj := h ((D k).checks j).val (List.mem_range.mpr ((D k).checks j).isLt)
    rwa [checkItem_exact,decide_eq_true_eq] at hj
  · intro h j hj
    let i := (D k).checks.symm ⟨j,List.mem_range.mp hj⟩
    have he : ((D k).checks i).val = j := congrArg Fin.val (Equiv.apply_symm_apply _ _)
    rw [← he,checkItem_exact,decide_eq_true_eq]
    exact h i

def checkedFinish (sid : Sid) (R : ReadFields F sid) (A : Algebra F D) (B : Crypto F D T)
    (I : CheckIndex F D) (k : ℕ) (tape seed packet tags : Word) (hist : List Word) : Word :=
  let labels := labelsPacked sid R A B k tape seed packet hist
  let exp := readLocal sid R k hist (expansion (F k) seed)
  if formatOK B k packet && tagsOK sid R A B I k (packetSalt (F k) packet) seed exp labels tags hist
    then true :: labels else [false]

def packCheck (P : Params) : Option (P.Row → P.L) → Word
  | none => [false]
  | some labels => true :: word (rows P P.labCode) labels

theorem checkedFinish_exact (sid : Sid) (R : ReadFields F sid) (A : Algebra F D) (B : Crypto F D T)
    (I : CheckIndex F D) (k : ℕ) (r : RecvCoins (F k)) (d : BitVec (F k).wb) (f4 : (F k).Flight4)
    (t : List (Entry (F k))) :
    let bank := table (R.fallback k) t
    checkedFinish sid R A B I k (word (recvCoins (F k) (T k) (D k)) r) (word (F k).seedCode r.ρ)
      (word (packetCode (F k)) f4.1) (word (tagVector (F k) (D k)) f4.2) (t.map (entry sid)) =
      packCheck (F k) (Receiver.onFlight4 bank (fun _ => d) r (some d) (some f4)) := by
  have he : expansion (F k) (word (F k).seedCode r.ρ) = addrWord (⟨.checkExp,r.ρ⟩ : (F k).Addr) := addr_exact _ _ _
  dsimp only [checkedFinish]
  erw [labelsPacked_exact,he,formatOK_exact,packetSalt_exact,readLocal_exact,tagsOK_exact]
  simp only [Receiver.onFlight4,Receiver.accepts,decide_true,Bool.true_and]
  split <;> rfl

end QromOT.BatchOT.Global.HonestQPTTags
