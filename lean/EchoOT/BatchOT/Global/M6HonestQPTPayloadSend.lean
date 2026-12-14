import EchoOT.BatchOT.Global.M6HonestQPTPayloadRecvPPT

/-! Honest sender payload from its actual output-address reads. -/

noncomputable section
set_option backward.isDefEq.respectTransparency false
namespace EchoOT.BatchOT.Global.M6HonestQPTPayload

open Cslib Cslib.Quantum Cslib.Probability Cslib.Crypto.Protocols.UC.Quantum
open EchoOT.BatchOT EchoOT.BatchOTq M6NetworkPorts M6NetworkCodecs M6HonestQPTState
open M6HonestQPTAddrWord M6HonestQPTReadWord M6HonestQPTField
open M6HonestQPTFirst (LocalWidths readLocal readLocal_exact readLocal_lift)
open M6HonestQPTFrame (FieldWidths)
open M6HonestQPTOrder M6HonestQPTRecord M6HonestQPTSparse ReceiverHonestProgram
open Turing.MultiTapeTM ComputableInPolyTime

variable {Sid : Type} [Session Sid] {F : ℕ → Params}
  {D : ∀ k, Fields (F k)} {T : ∀ k, TapeFields (F k)}

def sendAddr (A : Algebra F D) (B : Crypto F D T) (k j : ℕ)
    (seed correction labels delta salt bit : Word) : Word :=
  let b := xor bit (choiceBit correction j)
  let y := lamWord A k delta b (outAgg A B k j seed labels)
  addr (F k) .out (salt ++ outIndex (F k) j ++ b ++ y)

theorem sendAddr_exact (A : Algebra F D) (B : Crypto F D T) (k : ℕ) (j : Fin (F k).n)
    (c : SendCoins (F k)) (s : (F k).Flight4 × (F k).L) (f5 : (F k).Flight5) (b : ZMod 2) :
    let a := b + f5.2 j
    let y := lam (F k).π s.2 a (mix ((F k).outRow f5.1 j) c.r)
    sendAddr A B k j.val (word (D k).outSeed f5.1) (word (choice (F k)) f5.2)
      (word (rows (F k) (F k).labCode) c.r) (word (F k).labCode s.2)
      (word (F k).outSaltCode c.ζ) (word zmod2Code b) =
      addrWord (⟨.out,(c.ζ,j,a,y)⟩ : (F k).Addr) := by
  simp only [sendAddr,choiceBit_exact,outAgg_exact,xor_word,lamWord_exact,outIndex,outIndex_exact]
  exact out_exact c.ζ j _ _

def sendEntry (sid : Sid) (R : ReadFields F sid) (A : Algebra F D) (B : Crypto F D T) (k j : ℕ)
    (seed correction labels delta salt pairs bit : Word) (hist : List Word) : Word :=
  payloadEntry A B k (chosenCipher (F k) (D k) pairs bit j)
    (readLocal sid R k hist (sendAddr A B k j seed correction labels delta salt bit))

theorem sendEntry_exact (sid : Sid) (R : ReadFields F sid) (A : Algebra F D) (B : Crypto F D T)
    (k : ℕ) (j : Fin (F k).n) (c : SendCoins (F k)) (m : (F k).Pairs)
    (s : (F k).Flight4 × (F k).L) (f5 : (F k).Flight5) (b : ZMod 2) (t : List (Entry (F k))) :
    let bank := table (R.fallback k) t
    let a := b + f5.2 j
    let y := lam (F k).π s.2 a (mix ((F k).outRow f5.1 j) c.r)
    sendEntry sid R A B k j.val (word (D k).outSeed f5.1) (word (choice (F k)) f5.2)
      (word (rows (F k) (F k).labCode) c.r) (word (F k).labCode s.2)
      (word (F k).outSaltCode c.ζ) (word (pairs (F k) (D k)) m) (word zmod2Code b) (t.map (entry sid)) =
      word (D k).message (m j b + bank.out c.ζ j a y) := by
  simp only [sendEntry,chosenCipher_exact,sendAddr_exact,readLocal_exact]
  exact senderPayloadEntry_exact A B k (table (R.fallback k) t) c m s f5 j b

def sendAddrs (sid : Sid) (A : Algebra F D) (B : Crypto F D T)
    (k : ℕ) (seed correction labels delta salt : Word) : List Word :=
  let build j b := sendAddr A B k j seed correction labels delta salt [b]
  physicalBatch sid (GlobalLayout.addressBits (F k) Sid)
    (((List.range (F k).n).map (fun j => build j false)) ++ ((List.range (F k).n).map (fun j => build j true)))

def sendPacked (sid : Sid) (R : ReadFields F sid) (A : Algebra F D) (B : Crypto F D T)
    (k : ℕ) (seed correction labels delta salt pairs : Word) (hist : List Word) : Word :=
  let build j b := sendEntry sid R A B k j seed correction labels delta salt pairs [b] hist
  salt ++ ((List.range (F k).n).map (fun j => build j false ++ build j true)).flatten

abbrev outputPair (k : ℕ) (TT : (F k).Table) (c : SendCoins (F k)) (m : (F k).Pairs)
    (s : (F k).Flight4 × (F k).L) (f5 : (F k).Flight5) : (F k).Flight6 :=
  (c.ζ,fun j b => let v := b + f5.2 j
    m j b + TT.out c.ζ j v (lam (F k).π s.2 v (mix ((F k).outRow f5.1 j) c.r)))

private theorem range_map {X : Type} (n : ℕ) (f : ℕ → X) :
    (List.range n).map f = (List.finRange n).map (fun j => f j.val) := by
  change _ = (List.ofFn id).map (fun j : Fin n => f j.val)
  rw [List.map_range_eq_ofFn,List.map_ofFn]
  rfl

private theorem bit0 : word zmod2Code 0 = [false] := by decide
private theorem bit1 : word zmod2Code 1 = [true] := by decide

theorem sendAddrs_exact (sid : Sid) (A : Algebra F D) (B : Crypto F D T)
    (k : ℕ) (c : SendCoins (F k)) (s : (F k).Flight4 × (F k).L) (f5 : (F k).Flight5) :
    sendAddrs sid A B k (word (D k).outSeed f5.1) (word (choice (F k)) f5.2)
      (word (rows (F k) (F k).labCode) c.r) (word (F k).labCode s.2) (word (F k).outSaltCode c.ζ) =
      (readOrder (flight6Reads c s f5)).map (keyWord sid) := by
  let cell (j : Fin (F k).n) (a : ZMod 2) : (F k).Addr :=
    let v := a + f5.2 j
    ⟨.out,(c.ζ,j,v,lam (F k).π s.2 v (mix ((F k).outRow f5.1 j) c.r))⟩
  let xs := (List.finRange (F k).n).map (fun j => cell j 0) ++
    (List.finRange (F k).n).map (fun j => cell j 1)
  have hx : xs.toFinset = flight6Reads c s f5 := by
    ext x
    simp only [xs,List.toFinset_append,List.toFinset_map,Finset.mem_union,Finset.mem_image,
      List.mem_toFinset,List.mem_finRange,true_and,flight6Reads,Finset.mem_univ]
    change (∃ j, cell j 0 = x) ∨ (∃ j, cell j 1 = x) ↔ ∃ ja : Fin (F k).n × ZMod 2, cell ja.1 ja.2 = x
    constructor
    · rintro (⟨j,hj⟩|⟨j,hj⟩)
      · exact ⟨(j,0),hj⟩
      · exact ⟨(j,1),hj⟩
    · rintro ⟨⟨j,b⟩,hb⟩
      fin_cases b
      · exact Or.inl ⟨j,hb⟩
      · exact Or.inr ⟨j,hb⟩
  unfold sendAddrs
  dsimp only
  rw [range_map,range_map,← hx,← physicalBatch_exact]
  congr 1
  simp only [xs,List.map_append,List.map_map,Function.comp_def]
  congr 1
  · apply List.map_congr_left
    intro j _
    simpa only [bit0,cell] using sendAddr_exact A B k j c s f5 0
  · apply List.map_congr_left
    intro j _
    simpa only [bit1,cell] using sendAddr_exact A B k j c s f5 1

theorem sendPacked_exact (sid : Sid) (R : ReadFields F sid) (A : Algebra F D) (B : Crypto F D T)
    (k : ℕ) (c : SendCoins (F k)) (m : (F k).Pairs) (s : (F k).Flight4 × (F k).L) (f5 : (F k).Flight5)
    (t : List (Entry (F k))) :
    sendPacked sid R A B k (word (D k).outSeed f5.1) (word (choice (F k)) f5.2)
      (word (rows (F k) (F k).labCode) c.r) (word (F k).labCode s.2) (word (F k).outSaltCode c.ζ)
      (word (pairs (F k) (D k)) m) (t.map (entry sid)) =
      word (flight6 (F k) (D k)) (outputPair k (table (R.fallback k) t) c m s f5) := by
  unfold sendPacked
  dsimp only
  rw [M6PartyUniform.word_prod,range_map]
  change _ = _ ++ word (((D k).message.pi 2).pi (F k).n) _
  rw [M6SimQPT.packed_vector ((D k).message.pi 2) (outputPair k (table (R.fallback k) t) c m s f5).2]
  congr 2
  apply List.map_congr_left
  intro j _
  rw [M6SimQPT.packed_vector (D k).message ((outputPair k (table (R.fallback k) t) c m s f5).2 j)]
  have he : List.finRange 2 = [0,1] := by decide
  rw [he]
  simp only [List.map_cons,List.map_nil,List.flatten_cons,List.flatten_nil,List.append_nil]
  exact congrArg₂ List.append
    (by simpa only [bit0] using sendEntry_exact sid R A B k j c m s f5 0 t)
    (by simpa only [bit1] using sendEntry_exact sid R A B k j c m s f5 1 t)

end EchoOT.BatchOT.Global.M6HonestQPTPayload
