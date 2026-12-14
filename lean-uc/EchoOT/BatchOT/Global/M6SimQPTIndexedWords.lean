import EchoOT.BatchOT.Global.M6SimQPTAddressWords
import CslibFrontier.Computability.Machines.Turing.MultiTape.Internal.PolyTimeListMap

/-! # Charge generated address lists to one polynomial-size typed index range -/

noncomputable section
namespace EchoOT.BatchOT.Global.M6SimQPT

open EchoOT.BatchOTq Compact Receiver.Sim Receiver.HiddenSpike M6HonestQPTOrder
open Cslib Turing.MultiTapeTM ComputableInPolyTime

private theorem map_range_words {n : ℕ} (f : Fin n → List Bool) :
    (List.range n).map (fun j => if h : j < n then f ⟨j,h⟩ else []) =
      (List.finRange n).map f := by
  apply List.ext_getElem
  · simp
  · intro j h₁ h₂
    have hj : j < n := by simpa using h₁
    simp [hj]

/-- Running a uniformly computable per-index word builder for the actual
finite range gives one uniform strict polynomial-time list constructor. -/
theorem indexed_words_ppt {α : Type} {i : α ↪ List Bool} {n : α → ℕ}
    (wordAt : (a : α) → Fin (n a) → List Bool)
    (hn : ComputableInPolyTime n i encUnary)
    (hw : ComputableInPolyTime (fun q : α × ℕ =>
      if h : q.2 < n q.1 then wordAt q.1 ⟨q.2,h⟩ else []) (encProd i encUnary) encBits) :
    ComputableInPolyTime (fun a => (List.finRange (n a)).map (wordAt a)) i (encList encBits) := by
  refine (mapWithInput (range.comp hn)
    (f := fun a j => if h : j < n a then wordAt a ⟨j,h⟩ else []) hw).of_enc_eq fun a => ?_
  exact congrArg (encList encBits) (map_range_words (wordAt a)).symm

/-- The output-pad domain is indexed by the actual number of delivered
components. The per-index algorithm only has to compute one address. -/
theorem correction_words_ppt {α : Type} {i : α ↪ List Bool} {F : α → Params}
    (r : (a : α) → (F a).Row → (F a).L) (ζ : (a : α) → (F a).OutSalt)
    (f5 : (a : α) → (F a).Flight5)
    (hn : ComputableInPolyTime (fun a => (F a).n) i encUnary)
    (hw : ComputableInPolyTime (fun q : α × ℕ =>
      if j : q.2 < (F q.1).n then
        let y := yj (r q.1) (f5 q.1) ⟨q.2,j⟩
        addrWord (P := F q.1) ⟨.out,(ζ q.1,⟨q.2,j⟩,(F q.1).π y,y)⟩
      else []) (encProd i encUnary) encBits) :
    ComputableInPolyTime
      (fun a => (readOrder (receiverOutCells (r a) (ζ a) (f5 a))).map addrWord) i (encList encBits) := by
  apply receiver_addr_list_ppt (fun a => correctionReads (r a) (ζ a) (f5 a))
    (fun a => correctionReads_eq (r a) (ζ a) (f5 a))
  simpa only [correctionReads,List.map_map,Function.comp_def] using
    (indexed_words_ppt (fun a j =>
      let y := yj (r a) (f5 a) j
      addrWord (P := F a) ⟨.out,(ζ a,j,(F a).π y,y)⟩) hn hw)

theorem keys_first_words_ppt {α : Type} {i : α ↪ List Bool} {F : α → Params}
    (K : (a : α) → (F a).Flight1) (ρ : (a : α) → (F a).Seed)
    (hpacket : ComputableInPolyTime (fun a => (M6HonestQPTAddresses.packet (K a)).map addrWord)
      i (encList encBits))
    (hcheck : ComputableInPolyTime (fun a => addrWord (P := F a) ⟨.checkExp,ρ a⟩) i encBits)
    (htweak : ComputableInPolyTime (fun a => addrWord (P := F a) ⟨.tweakExp,ρ a⟩) i encBits) :
    ComputableInPolyTime (fun a => (readOrder (packetReads (K a) ∪ tagReads (ρ a))).map addrWord)
      i (encList encBits) := by
  apply receiver_addr_list_ppt (fun a => keysFirst (K a) (ρ a)) (fun a => keysFirst_eq (K a) (ρ a))
  have ht := (cons encBits).comp (htweak.prod (const []))
  have htags := (cons encBits).comp (hcheck.prod ht)
  exact (listAppend encBits).comp (hpacket.prod htags) |>.of_enc_eq (fun a => by
    simp [keysFirst,M6HonestQPTAddresses.tag])

theorem keys_second_words_ppt {α : Type} {i : α ↪ List Bool} {F : α → Params}
    (Index : (a : α) → (F a).Check ≃ Fin (Fintype.card (F a).Check))
    (r : (a : α) → (F a).Row → (F a).L) (η : (a : α) → (F a).Salt)
    (K : (a : α) → (F a).Flight1) (ρ : (a : α) → (F a).Seed) (T : (a : α) → (F a).Table)
    (hpacket : ComputableInPolyTime (fun a => (M6HonestQPTAddresses.packet₂ (K a) (T a)).map addrWord)
      i (encList encBits))
    (hc : ComputableInPolyTime (fun a => Fintype.card (F a).Check) i encUnary)
    (hcell : ComputableInPolyTime (fun q : α × ℕ =>
      if hj : q.2 < Fintype.card (F q.1).Check then
        let j := (Index q.1).symm ⟨q.2,hj⟩
        let x := xj (r q.1) (T q.1) (ρ q.1) j
        addrWord (P := F q.1) ⟨.bit,(η q.1,ρ q.1,j,(F q.1).π x,x)⟩
      else []) (encProd i encUnary) encBits) :
    ComputableInPolyTime (fun a =>
      (readOrder (packetReads₂ (K a) (T a) ∪ receiverTagCells (r a) (η a) (ρ a) (T a))).map addrWord)
      i (encList encBits) := by
  apply receiver_addr_list_ppt (fun a => keysSecond (Index a) (r a) (η a) (K a) (ρ a) (T a))
    (fun a => keysSecond_eq (Index a) (r a) (η a) (K a) (ρ a) (T a))
  have htags := indexed_words_ppt (fun a k =>
    let j := (Index a).symm k
    let x := xj (r a) (T a) (ρ a) j
    addrWord (P := F a) ⟨.bit,(η a,ρ a,j,(F a).π x,x)⟩) hc hcell
  exact (listAppend encBits).comp (hpacket.prod htags) |>.of_enc_eq (fun a => by
    simp only [keysSecond, List.map_append, List.map_map, Function.comp_def])

end EchoOT.BatchOT.Global.M6SimQPT
