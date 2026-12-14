import EchoOT.BatchOT.Global.M7GatesCoord
import EchoOT.BatchOT.Global.M7RateWidths
import EchoOT.BatchOT.Global.M6TestLedger

/-! # Polynomial bank and frame bounds for the growing hash coordinates -/

noncomputable section
set_option backward.isDefEq.respectTransparency false
namespace EchoOT.BatchOT.Global.M7RateDims

open Cslib Cslib.Crypto.Protocols.UC.Quantum
open EchoOT.BatchOTq FS.Growing38 M6Hash M6PartyUniform
open Turing.MultiTapeTM ComputableInPolyTime

variable (R : Row)

private def kindIndex := Fintype.equivFin ForeignSeed.Kind

private def argMax (k : ℕ) :=
  BitCode.supWidth kindIndex (M7Gates.argCode (params R k))

private theorem argMax_ppt : ComputableInPolyTime (argMax R) encUnary encUnary :=
  maxWidth_ppt (A := fun k i => M7Gates.argCode (params R k) (kindIndex.symm i))
    (fun i => M7Gates.argWidth R (kindIndex.symm i))

def dims (Sid : Type) [Session Sid] :
    M6Fixed.Widths (params R) (Session.wire (Sid := Sid)).enc (M7Gates.coord R) where
  input k := (Session.wire (Sid := Sid)).width + argMax R k
  output k := GlobalLayout.answerBits (params R k)
  field k := max 1 (max ((Session.wire (Sid := Sid)).width + argMax R k)
    (GlobalLayout.answerBits (params R k)))
  address k d := by
    have h := BitCode.le_supWidth kindIndex (M7Gates.argCode (params R k)) d.2
    change (M7Gates.coord R k d.2).addressWidth ≤ argMax R k at h
    rcases d with ⟨_ | _, i⟩ <;> dsimp only at h
    · simp only [domainAddressWidth, Bool.false_eq_true, ite_false]
      omega
    · simp only [domainAddressWidth, ite_true, Coordinates.withSession]
      omega
  result := M7Field.reply_le R
  modulus k d := by
    have h := BitCode.le_supWidth kindIndex (M7Gates.argCode (params R k)) d.2
    change (M7Gates.coord R k d.2).addressWidth ≤ argMax R k at h
    have hb : (M7Gates.coord R k d.2).replyWidth ≤ GlobalLayout.answerBits (params R k) :=
      M7Field.reply_le R k d.2
    rcases d with ⟨_ | _, i⟩ <;> dsimp only at h hb
    · simp only [domainWidth, Bool.false_eq_true, ite_false, Coordinates.fieldWidth]
      omega
    · simp only [domainWidth, ite_true, Coordinates.withSession, Coordinates.fieldWidth]
      omega
  ipoly := (unary_add' (const (Session.wire (Sid := Sid)).width) (argMax_ppt R)).polynomiallyBounded
  opoly := (M7RateWidths.answer R).polynomiallyBounded
  fpoly := (unary_max.comp ((const 1).prod (unary_max.comp
    ((unary_add' (const (Session.wire (Sid := Sid)).width) (argMax_ppt R)).prod
      (M7RateWidths.answer R))))).polynomiallyBounded
  frames := (unary_add' (unary_add' (const 1) (M7RateWidths.address R Sid))
    (M7RateWidths.answer R)).polynomiallyBounded

end EchoOT.BatchOT.Global.M7RateDims
