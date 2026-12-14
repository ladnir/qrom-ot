import EchoOT.BatchOT.Global.M6PassiveQPTZero

/-! # Recovering the two simulated bits per check -/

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


private theorem pair_bits (v : ZMod 2 → ZMod 2) :
    word (both zmod2Code) v = word zmod2Code (v 0) ++ word zmod2Code (v 1) := by
  change word (zmod2Code.pi 2) (fun i => v ((ZMod.finEquiv 2) i)) = _
  rw [M6SimQPT.packed_vector,show List.finRange 2 = [0,1] by decide]
  simp only [List.map_cons,List.map_nil,List.flatten_cons,List.flatten_nil,List.append_nil]
  rfl

private theorem second (x : ZMod 2) (y : Word) :
    (word zmod2Code x ++ y).drop 1 = y := by
  have e : (word zmod2Code x).length = 1 := M6PartyUniform.length_word _ _
  rw [← e,List.drop_left]

def tagPair (sid : Sid) (R : ReadFields F sid) (A : Algebra F D) (B : Crypto F D T)
    (I : CheckIndex F D) (k j : ℕ) (salt seed tags : Word) (hist : List Word) :=
  let pair := slice tags (j * 2) 2
  if zeroColumn B I k j (readLocal sid R k hist (expansion (F k) seed)) then
    B.bitOut.run (k,readLocal sid R k hist (zeroAddr A I k j salt seed)) ++ pair.drop 1
  else pair

set_option maxHeartbeats 600000 in
theorem tagPair_exact (sid : Sid) (R : ReadFields F sid) (A : Algebra F D) (B : Crypto F D T)
    (I : CheckIndex F D) (k : ℕ) (j : (F k).Check) (η : (F k).Salt) (ρ : (F k).Seed)
    (v : (F k).Check → ZMod 2 → ZMod 2) (t : List (Entry (F k))) :
    tagPair sid R A B I k ((D k).checks j).val (word (F k).saltCode η)
      (word (F k).seedCode ρ) (word (checks (F k) (D k) (both zmod2Code)) v) (t.map (entry sid)) =
      word (both zmod2Code) (passiveTags (table (R.fallback k) t) η ρ v j) := by
  have h := M6FixedCodec.slice_vector (both zmod2Code) (fun i => v ((D k).checks.symm i)) ((D k).checks j)
  have he : slice (word (checks (F k) (D k) (both zmod2Code)) v) (((D k).checks j).val * 2) 2 =
      word (both zmod2Code) (v j) :=
    h.trans (congrArg (fun i => word (both zmod2Code) (v i)) (Equiv.symm_apply_apply _ _))
  have hx : expansion (F k) (word (F k).seedCode ρ) = addrWord (⟨.checkExp,ρ⟩ : (F k).Addr) :=
    addr_exact _ _ _
  dsimp only [tagPair]
  rw [he,hx,readLocal_exact,zeroAddr_exact,readLocal_exact]
  let bank := table (R.fallback k) t
  erw [B.bitOut_exact k (bank.bit η ρ j 0 0)]
  have hn : (1 : ZMod 2) ≠ 0 := by decide
  have heq := zeroColumn_exact B I k j (bank.checkExp ρ)
  rw [pair_bits (v j),pair_bits (passiveTags (table (R.fallback k) t) η ρ v j), second]
  by_cases h0 : (F k).column (bank.checkExp ρ) j = 0
  · erw [ite_eq_left (heq.mpr h0)]
    unfold bank at h0
    simp [passiveTags,hiddenTags,hn,h0,bank]
  · erw [ite_eq_right (mt heq.mp h0)]
    unfold bank at h0
    simp [passiveTags,hiddenTags,hn,h0]

end EchoOT.BatchOT.Global.M6PassiveQPT
