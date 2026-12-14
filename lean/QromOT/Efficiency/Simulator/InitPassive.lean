import QromOT.Efficiency.Simulator.InitOther
import QromOT.Efficiency.Execution.PartyUniformTagged

/-! # Strict encoding of fresh passive simulator states -/

noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1200000
namespace QromOT.BatchOT.Global.SimQPT

open Cslib Cslib.Probability Cslib.Crypto.Protocols.UC Cslib.Crypto.Protocols.UC.Quantum
open QromOT.BatchOT QromOT.BatchOTq Compact Receiver.Rows CertifiedNetworkCodecs CertifiedNetworkPorts
open HonestQPTState (TapeFields)
open Turing.MultiTapeTM ComputableInPolyTime

variable {P : Params}

def passivePadding (T : TapeFields P) (D : Fields P) {H : RowHiding P} (tail : BitCode H.Tail) : ℕ :=
  max (fresh P T D tail).width (active P D).width - (fresh P T D tail).width

theorem word_passiveFresh (T : TapeFields P) (D : Fields P) {H : RowHiding P} (tail : BitCode H.Tail)
    (s : PassiveCoins H) :
    word (honestMemory P T D tail) (PassiveRuntime.Memory.fresh s) =
      CertifiedPartyUniform.tagWord (0 : Fin 2) ++ word (fresh P T D tail) s ++
        List.replicate (passivePadding T D tail) false := by
  change List.ofFn (Fin.append (BitCode.natBits (BitCode.tagWidth 2) 0)
    (BitCode.padBits _ ((fresh P T D tail).enc s))) = _
  rw [List.ofFn_fin_append, CertifiedPartyUniform.ofFn_padBits]
  · simp only [List.append_assoc, word, Function.Embedding.coeFn_mk]
    congr 3
    simp [passivePadding, BitCode.supWidth, Fin.univ_succ]
    rfl
  · simp only [BitCode.supWidth, Fin.univ_succ]
    exact le_max_left _ _

theorem passive_fresh_ppt {α : Type} {i : α ↪ List Bool}
    (F : α → Params) (T : ∀ a, TapeFields (F a)) (D : ∀ a, Fields (F a))
    (H : ∀ a, RowHiding (F a)) (tail : ∀ a, BitCode (H a).Tail)
    (draw : ∀ a, ProbComp (PassiveCoins (H a)))
    (hdraw : IsPPTOn i encBits (fun a => word (fresh (F a) (T a) (D a) (tail a)) <$> draw a))
    (hpad : ComputableInPolyTime (fun a => List.replicate (passivePadding (T a) (D a) (tail a)) false)
      i encBits) :
    IsPPTOn i encBits (fun a => (fun s =>
      word (honestMemory (F a) (T a) (D a) (tail a)) (PassiveRuntime.Memory.fresh s)) <$> draw a) := by
  apply IsOraclePPTOn.isPPTOn
  refine ((hdraw.isOraclePPTOn (Operation := Empty)).map_with
    (f := fun a w => CertifiedPartyUniform.tagWord (0 : Fin 2) ++ w ++ List.replicate (passivePadding (T a) (D a) (tail a)) false)
    (bitsAppend (bitsAppend (const (CertifiedPartyUniform.tagWord (0 : Fin 2))) (snd _ _))
      (hpad.comp (fst _ _)))).of_eq ?_
  intro a
  simp only [ProbOracleComp.sample_map, Functor.map_map]
  congr 1
  funext s
  exact (word_passiveFresh (T a) (D a) (tail a) s).symm

end QromOT.BatchOT.Global.SimQPT
