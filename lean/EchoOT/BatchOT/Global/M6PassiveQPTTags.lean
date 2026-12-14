import EchoOT.BatchOT.Global.M6PassiveQPTPairs

/-! # One sparse batch for the simulated tags -/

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


variable {Ch : Type}
  (fetch : ℕ → Word → FunctionOracleComp (DeviceOperation ⊕ Ch) Word)

def tagsPhase (sid : Sid) (R : ReadFields F sid) (A : Algebra F D) (B : Crypto F D T)
    (I : CheckIndex F D) (k : ℕ) (salt seed tags : Word) :=
  M6PortBatch.staged sid R fetch k (zeroBatch sid A I k salt seed) (fun _ => [])
    (tagPairs sid R A B I k salt seed tags)

theorem tagsPhase_exact (sid : Sid) (R : ReadFields F sid) (A : Algebra F D) (B : Crypto F D T)
    (I : CheckIndex F D)
    (k : ℕ) (interpret : (q : ReceiverPhysicalTrigger.Action (F k)) →
      FunctionOracleComp (DeviceOperation ⊕ Ch) (ReceiverPhysicalTrigger.ActionSpec (F k) q))
    (he : ∀ x, fetch k (keyWord sid x) =
      List.ofFn <$> interpret (.inl ⟨.main,code (F k).Addr x⟩))
    (η : (F k).Salt) (ρ : (F k).Seed) (v : (F k).Check → ZMod 2 → ZMod 2) :
    tagsPhase fetch sid R A B I k (word (F k).saltCode η) (word (F k).seedCode ρ)
      (word (checks (F k) (D k) (both zmod2Code)) v) =
    word (checks (F k) (D k) (both zmod2Code)) <$> ProbOracleComp.simulate interpret
      (readValue (R.fallback k) (zeroTagReads η ρ) (fun _ => ∅) (fun t => passiveTags t η ρ v)) := by
  rw [tagsPhase,zeroBatch_exact]
  exact M6PortBatch.staged_exact sid R fetch k interpret he _ _ _ _ _ _
    (fun t => by simp [readOrder]) (tagPairs_exact sid R A B I k η ρ v)

theorem tagsPhase_lift [DecidableEq Ch]
    (hf : IsOraclePPTOn (encProd encUnary encBits) encBits
      (fun p : ℕ × Word => fetch p.1 p.2))
    (sid : Sid) (R : ReadFields F sid) (A : Algebra F D) (B : Crypto F D T)
    (I : CheckIndex F D) (w : FieldWidths F D T) (wa : LocalWidths F)
    (hk : ComputableInPolyTime k input encUnary)
    (ht : ComputableInPolyTime salt input encBits) (hs : ComputableInPolyTime seed input encBits)
    (hu : ComputableInPolyTime tags input encBits) :
    IsOraclePPTOn input encBits (fun x => tagsPhase fetch sid R A B I (k x) (salt x) (seed x) (tags x)) := by
  let p := ComputableInPolyTime.fst input (encList encBits)
  exact M6PortBatch.staged_ppt sid R fetch hf (next := fun _ _ => [])
    (finish := fun x => tagPairs sid R A B I (k x) (salt x) (seed x) (tags x)) hk
    (zeroBatch_lift sid R A I w wa hk ht hs) (const [])
    (by simpa only [Function.comp_def] using
      tagPairs_lift sid R A B I w wa (hk.comp p) (ht.comp p) (hs.comp p) (hu.comp p) (ComputableInPolyTime.snd input (encList encBits)))

end EchoOT.BatchOT.Global.M6PassiveQPT
