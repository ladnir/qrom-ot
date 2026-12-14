import EchoOT.BatchOT.Global.M6PassiveQPTPair

/-! # Packing all hidden tags -/

noncomputable section
set_option backward.isDefEq.respectTransparency false
namespace EchoOT.BatchOT.Global.M6PassiveQPT

open Cslib Cslib.Crypto.Protocols.UC.Quantum
open EchoOT.BatchOT EchoOT.BatchOTq M6NetworkPorts M6NetworkCodecs M6HonestQPTState
open M6HonestQPTField M6HonestQPTReadWord M6HonestQPTAddrWord M6HonestQPTRecord M6HonestQPTSparse M6HonestQPTOrder
open M6HonestQPTFirst (rowWord rowWord_lift LocalWidths readLocal readLocal_exact readLocal_lift)
open M6HonestQPTFrame (FieldWidths tapeRow tapeRow_exact tapeRow_lift slice)
open Turing.MultiTapeTM ComputableInPolyTime

variable {Sid : Type} [Session Sid] {F : ℕ → Params}
  {D : ∀ k, Fields (F k)} {T : ∀ k, TapeFields (F k)}


open M6HonestQPTTags M6HonestQPTSender
open EchoOT.BatchOT.Passive Compact
open M6SimQPT (checks both)
open M6HonestQPTFrame (slice_lift)


open Cslib.Quantum Cslib.Probability ReceiverHonestProgram
variable {α : Type} {input : α ↪ Word} {k j : α → ℕ} {salt seed tags : α → Word}
  {hist : α → List Word}


theorem tagPair_lift (sid : Sid) (R : ReadFields F sid) (A : Algebra F D) (B : Crypto F D T)
    (I : CheckIndex F D) (w : FieldWidths F D T) (wa : LocalWidths F)
    (hk : ComputableInPolyTime k input encUnary) (hj : ComputableInPolyTime j input encUnary)
    (ht : ComputableInPolyTime salt input encBits) (hs : ComputableInPolyTime seed input encBits)
    (hu : ComputableInPolyTime tags input encBits) (hh : ComputableInPolyTime hist input (encList encBits)) :
    ComputableInPolyTime (fun a => tagPair sid R A B I (k a) (j a) (salt a) (seed a)
      (tags a) (hist a)) input encBits := by
  have hz := zeroColumn_lift B I w hk hj (readLocal_lift sid R hk hh (addr_lift .checkExp wa hk hs))
  have hr := B.bitOut.ppt.comp (hk.prod (readLocal_lift sid R hk hh (zeroAddr_lift A I wa hk hj ht hs)))
  have hp := slice_lift hu (unary_mul' hj (const 2)) (const 2)
  exact hz.ite (bitsAppend hr (bitsDropWithInput hp (const 1))) hp

def tagPairs (sid : Sid) (R : ReadFields F sid) (A : Algebra F D) (B : Crypto F D T)
    (I : CheckIndex F D) (k : ℕ) (salt seed tags : Word) (hist : List Word) :=
  ((List.range (Fintype.card (F k).Check)).map
    (fun j => tagPair sid R A B I k j salt seed tags hist)).flatten

theorem tagPairs_exact (sid : Sid) (R : ReadFields F sid) (A : Algebra F D) (B : Crypto F D T)
    (I : CheckIndex F D) (k : ℕ) (η : (F k).Salt) (ρ : (F k).Seed)
    (v : (F k).Check → ZMod 2 → ZMod 2) (t : List (Entry (F k))) :
    tagPairs sid R A B I k (word (F k).saltCode η) (word (F k).seedCode ρ)
      (word (checks (F k) (D k) (both zmod2Code)) v) (t.map (entry sid)) =
      word (checks (F k) (D k) (both zmod2Code))
        (passiveTags (table (R.fallback k) t) η ρ v) := by
  rw [tagPairs,range_map]
  change _ = word ((both zmod2Code).pi (Fintype.card (F k).Check))
    (fun j => passiveTags (table (R.fallback k) t) η ρ v ((D k).checks.symm j))
  rw [M6SimQPT.packed_vector]
  congr 1
  apply List.map_congr_left
  intro j _
  simpa only [Equiv.apply_symm_apply] using tagPair_exact sid R A B I k ((D k).checks.symm j) η ρ v t

theorem tagPairs_lift (sid : Sid) (R : ReadFields F sid) (A : Algebra F D) (B : Crypto F D T)
    (I : CheckIndex F D) (w : FieldWidths F D T) (wa : LocalWidths F)
    (hk : ComputableInPolyTime k input encUnary)
    (ht : ComputableInPolyTime salt input encBits) (hs : ComputableInPolyTime seed input encBits)
    (hu : ComputableInPolyTime tags input encBits) (hh : ComputableInPolyTime hist input (encList encBits)) :
    ComputableInPolyTime (fun a => tagPairs sid R A B I (k a) (salt a) (seed a)
      (tags a) (hist a)) input encBits := by
  let p := ComputableInPolyTime.fst input encUnary
  exact bitsFlatten (mapWithInput (ComputableInPolyTime.range.comp (w.checks.comp hk))
    (f := fun a j => tagPair sid R A B I (k a) j (salt a) (seed a) (tags a) (hist a))
    (tagPair_lift sid R A B I w wa (hk.comp p) (ComputableInPolyTime.snd _ _)
      (ht.comp p) (hs.comp p) (hu.comp p) (hh.comp p)))

end EchoOT.BatchOT.Global.M6PassiveQPT
