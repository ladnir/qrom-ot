import EchoOT.BatchOT.Global.M6SimQPTSenderDecisionPayload

/-! Both extracted output slots, in the canonical sparse oracle schedule. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
namespace EchoOT.BatchOT.Global.M6SimQPTExplicit

open Cslib Cslib.Quantum Cslib.Probability Cslib.Crypto.Protocols.UC.Quantum
open EchoOT.BatchOT EchoOT.BatchOTq EchoOT.BatchOTq.Sender Compact CorruptSender
open M6NetworkCodecs M6NetworkPorts M6HonestQPTState M6HonestQPTField
open M6HonestQPTAddrWord M6HonestQPTReadWord M6HonestQPTOrder M6HonestQPTSparse M6HonestQPTRecord
open M6HonestQPTPayload
open M6HonestQPTFirst (LocalWidths)
open M6HonestQPTFrame (FieldWidths)
open Turing.MultiTapeTM ComputableInPolyTime

variable {Sid : Type} [Session Sid] {F : ℕ → Params} {D : ∀ k, Fields (F k)}
  {T : ∀ k, TapeFields (F k)}

def extractAddrs (sid : Sid) (A : Algebra F D) (k : ℕ)
    (d y u ζ : Word) : List Word :=
  physicalBatch sid (GlobalLayout.addressBits (F k) Sid)
    (((List.range (F k).n).map fun j =>
      [extractAddr A k j [false] d y u ζ,extractAddr A k j [true] d y u ζ]).flatten)

def extractPairWords (sid : Sid) (R : ReadFields F sid) (A : Algebra F D) (B : Crypto F D T)
    (k : ℕ) (d y u ζ Y : Word) (hist : List Word) : Word :=
  ((List.range (F k).n).map fun j =>
      extractMessage sid R A B k j [false] d y u ζ Y hist ++
      extractMessage sid R A B k j [true] d y u ζ Y hist).flatten

private theorem range_map {X : Type} (n : ℕ) (f : ℕ → X) :
    (List.range n).map f = (List.finRange n).map (fun j => f j.val) := by
  change _ = (List.ofFn id).map (fun j : Fin n => f j.val)
  rw [List.map_range_eq_ofFn,List.map_ofFn]
  rfl

theorem extractPairWords_exact (sid : Sid) (R : ReadFields F sid) (A : Algebra F D) (B : Crypto F D T)
    (k : ℕ) (fin : SimFin (F k)) (Y : (F k).Flight6) (hist : List (Entry (F k))) :
    extractPairWords sid R A B k (word (F k).labCode fin.D)
      (word ((F k).labCode.pi (F k).n) fin.ystar) (word (choice (F k)) fin.u)
      (word (F k).outSaltCode Y.1) (word (pairs (F k) (D k)) Y.2) (hist.map (entry sid)) =
    word (pairs (F k) (D k))
      (simPairs ((table (R.fallback k) hist).out Y.1) fin.D fin.ystar fin.u Y.2) := by
  rw [extractPairWords,range_map]
  let msgs := simPairs ((table (R.fallback k) hist).out Y.1) fin.D fin.ystar fin.u Y.2
  change _ = word (((D k).message.pi 2).pi (F k).n) msgs
  erw [M6SimQPT.packed_vector ((D k).message.pi 2)
    (show Fin (F k).n → Fin 2 → (F k).M from msgs)]
  congr 1
  apply List.map_congr_left
  intro j _
  have h0 : [false] = word zmod2Code 0 := rfl
  have h1 : [true] = word zmod2Code 1 := rfl
  rw [h0,h1,extractMessage_exact,extractMessage_exact]
  erw [M6SimQPT.packed_vector (D k).message (show Fin 2 → (F k).M from msgs j)]
  simp [List.finRange,msgs]

private def outputPoints (k : ℕ) (fin : SimFin (F k)) (ζ : (F k).OutSalt) :
    List (F k).Addr :=
  ((List.finRange (F k).n).map fun j =>
    [SimSender.outAddress ζ fin (j,0),SimSender.outAddress ζ fin (j,1)]).flatten

private theorem outputPoints_toFinset (k : ℕ) (fin : SimFin (F k)) (ζ : (F k).OutSalt) :
    (outputPoints k fin ζ).toFinset = Finset.univ.image (SimSender.outAddress ζ fin) := by
  ext a
  simp only [List.mem_toFinset,outputPoints,List.mem_flatten,List.mem_map,List.mem_finRange,
    true_and,Finset.mem_image,Finset.mem_univ]
  constructor
  · rintro ⟨_,⟨j,rfl⟩,ha⟩
    simp only [List.mem_cons,List.not_mem_nil,or_false] at ha
    rcases ha with rfl|rfl
    · exact ⟨(j,0),rfl⟩
    · exact ⟨(j,1),rfl⟩
  · rintro ⟨⟨j,b⟩,rfl⟩
    have hb : ∀ b : ZMod 2, b = 0 ∨ b = 1 := by decide
    refine ⟨_,⟨j,rfl⟩,?_⟩
    rcases hb b with rfl|rfl <;> simp

theorem extractAddrs_exact (sid : Sid) (A : Algebra F D) (k : ℕ) (fin : SimFin (F k)) (ζ : (F k).OutSalt) :
    extractAddrs sid A k (word (F k).labCode fin.D)
      (word ((F k).labCode.pi (F k).n) fin.ystar) (word (choice (F k)) fin.u)
      (word (F k).outSaltCode ζ) =
    (readOrder (Finset.univ.image (SimSender.outAddress ζ fin))).map (keyWord sid) := by
  rw [extractAddrs,range_map,← outputPoints_toFinset,← physicalBatch_exact]
  congr 1
  unfold outputPoints
  rw [List.map_flatten,List.map_map]
  congr 1
  apply List.map_congr_left
  intro j _
  have h0 : [false] = word zmod2Code 0 := rfl
  have h1 : [true] = word zmod2Code 1 := rfl
  rw [h0,h1,extractAddr_exact,extractAddr_exact]
  rfl

end EchoOT.BatchOT.Global.M6SimQPTExplicit
