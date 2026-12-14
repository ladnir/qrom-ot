import EchoOT.BatchOT.Global.M6PassiveQPTPacketTime

/-! # Identifying the exceptional zero column in the passive transcript -/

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


def zeroColumn (B : Crypto F D T) (I : CheckIndex F D) (k j : ℕ) (exp : Word) : Bool :=
  let is := List.range (Fintype.card (F k).Row)
  decide (is.map (fun i => B.column.run (k,exp,I.run k j,rowWord (F k) i)) =
    is.map (fun _ => word zmod2Code 0))

theorem zeroColumn_exact (B : Crypto F D T) (I : CheckIndex F D)
    (k : ℕ) (j : (F k).Check) (exp : (F k).CheckVal) :
    zeroColumn B I k ((D k).checks j).val (mainWord (F k) .checkExp exp) = true ↔
      (F k).column exp j = 0 := by
  simp only [zeroColumn,decide_eq_true_eq,List.map_inj_left,List.mem_range,I.exact]
  constructor
  · intro h
    funext i
    have e := h ((F k).rowEnum i).val ((F k).rowEnum i).isLt
    rw [rowWord,rowIndex_exact,B.column_exact] at e
    exact (word zmod2Code).injective e
  · intro h i hi
    let r := (F k).rowEnum.symm ⟨i,hi⟩
    have he : ((F k).rowEnum r).val = i := by simp [r]
    rw [← he,rowWord,rowIndex_exact,B.column_exact,h]
    rfl

theorem zeroColumn_lift (B : Crypto F D T) (I : CheckIndex F D) (w : FieldWidths F D T)
    {α : Type} {input : α ↪ Word} {k j : α → ℕ} {exp : α → Word}
    (hk : ComputableInPolyTime k input encUnary) (hj : ComputableInPolyTime j input encUnary)
    (he : ComputableInPolyTime exp input encBits) :
    ComputableInPolyTime (fun a => zeroColumn B I (k a) (j a) (exp a)) input encBool := by
  let p := ComputableInPolyTime.fst input encUnary
  let i := ComputableInPolyTime.snd input encUnary
  let u := ComputableInPolyTime.range.comp (w.rows.comp hk)
  exact decide_eq' (mapWithInput u
    (f := fun a i => B.column.run (k a,exp a,I.run (k a) (j a),rowWord (F (k a)) i))
    (B.column.ppt.comp ((hk.comp p).prod ((he.comp p).prod
      (((I.ppt.comp (hk.prod hj)).comp p).prod (rowWord_lift w (hk.comp p) i))))))
    (mapWithInput u (f := fun _ _ => word zmod2Code 0) (const _))

end EchoOT.BatchOT.Global.M6PassiveQPT
