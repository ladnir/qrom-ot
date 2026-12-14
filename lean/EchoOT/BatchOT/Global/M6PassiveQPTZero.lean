import EchoOT.BatchOT.Global.M6PassiveQPTColumn

/-! # Encoding only the zero-slot reads of the passive simulator -/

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


def zeroAddr (A : Algebra F D) (I : CheckIndex F D) (k j : ℕ) (salt seed : Word) :=
  addr (F k) .bit (salt ++ seed ++ I.run k j ++ word zmod2Code 0 ++ A.zero k)

theorem zeroAddr_exact (A : Algebra F D) (I : CheckIndex F D) (k : ℕ)
    (j : (F k).Check) (η : (F k).Salt) (ρ : (F k).Seed) :
    zeroAddr A I k ((D k).checks j).val (word (F k).saltCode η) (word (F k).seedCode ρ) =
      addrWord (⟨.bit,(η,ρ,j,0,0)⟩ : (F k).Addr) := by
  rw [zeroAddr,I.exact,A.zero_exact]
  exact tag_exact η ρ j 0 0

def zeroBatch (sid : Sid) (A : Algebra F D) (I : CheckIndex F D) (k : ℕ) (salt seed : Word) :=
  physicalBatch sid (GlobalLayout.addressBits (F k) Sid) (expansion (F k) seed ::
    (List.range (Fintype.card (F k).Check)).map fun j => zeroAddr A I k j salt seed)

theorem zeroBatch_exact (sid : Sid) (A : Algebra F D) (I : CheckIndex F D)
    (k : ℕ) (η : (F k).Salt) (ρ : (F k).Seed) :
    zeroBatch sid A I k (word (F k).saltCode η) (word (F k).seedCode ρ) =
      (readOrder (zeroTagReads η ρ)).map (keyWord sid) := by
  let f (j : (F k).Check) : (F k).Addr := ⟨.bit,(η,ρ,j,0,0)⟩
  let xs : List (F k).Addr := ⟨.checkExp,ρ⟩ ::
    (List.finRange (Fintype.card (F k).Check)).map (fun i => f ((D k).checks.symm i))
  have hx : zeroTagReads η ρ = xs.toFinset := by
    ext x
    simp only [xs,zeroTagReads,List.mem_toFinset,List.mem_cons,List.mem_map,List.mem_finRange,
      true_and,Finset.mem_union,Finset.mem_singleton,Finset.mem_image,Finset.mem_univ]
    constructor
    · rintro (h | ⟨j,h⟩)
      · exact .inl h
      · exact .inr ⟨(D k).checks j, by simpa [f] using h⟩
    · rintro (h | ⟨j,h⟩)
      · exact .inl h
      · exact .inr ⟨(D k).checks.symm j,h⟩
  rw [zeroBatch,range_map,hx,← physicalBatch_exact]
  congr 1
  simp only [xs,List.map_cons,List.map_map,Function.comp_def]
  refine congrArg₂ List.cons (addr_exact _ _ _) ?_
  apply List.map_congr_left
  intro i _
  simpa only [Equiv.apply_symm_apply,f] using zeroAddr_exact A I k ((D k).checks.symm i) η ρ

theorem zeroAddr_lift (A : Algebra F D) (I : CheckIndex F D) (wa : LocalWidths F)
    (hk : ComputableInPolyTime k input encUnary) (hj : ComputableInPolyTime j input encUnary)
    (ht : ComputableInPolyTime salt input encBits) (hs : ComputableInPolyTime seed input encBits) :
    ComputableInPolyTime (fun a => zeroAddr A I (k a) (j a) (salt a) (seed a)) input encBits :=
  addr_lift .bit wa hk (bitsAppend (bitsAppend
    (bitsAppend (bitsAppend ht hs) (I.ppt.comp (hk.prod hj))) (const (word zmod2Code 0))) (A.zero_ppt.comp hk))

theorem zeroBatch_lift (sid : Sid) (R : ReadFields F sid) (A : Algebra F D) (I : CheckIndex F D)
    (w : FieldWidths F D T) (wa : LocalWidths F)
    (hk : ComputableInPolyTime k input encUnary)
    (ht : ComputableInPolyTime salt input encBits) (hs : ComputableInPolyTime seed input encBits) :
    ComputableInPolyTime (fun a => zeroBatch sid A I (k a) (salt a) (seed a)) input (encList encBits) := by
  let p := ComputableInPolyTime.fst input encUnary
  have h := mapWithInput (ComputableInPolyTime.range.comp (w.checks.comp hk))
    (f := fun a j => zeroAddr A I (k a) j (salt a) (seed a))
    (zeroAddr_lift A I wa (hk.comp p) (ComputableInPolyTime.snd _ _) (ht.comp p) (hs.comp p))
  exact physicalBatch_lift sid (R.addressWidth.comp hk)
    ((cons encBits).comp ((addr_lift .checkExp wa hk hs).prod h))

end EchoOT.BatchOT.Global.M6PassiveQPT
