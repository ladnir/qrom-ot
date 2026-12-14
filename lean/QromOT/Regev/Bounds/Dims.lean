import QromOT.Regev.Oracle.Coord
import QromOT.Regev.Bounds.Widths
import QromOT.Efficiency.Execution.TestLedger

/-! # Polynomial bank and frame bounds for the growing hash coordinates -/

noncomputable section
set_option backward.isDefEq.respectTransparency false
namespace QromOT.BatchOT.Global.RegevRateDims

open Cslib Cslib.Crypto.Protocols.UC.Quantum
open QromOT.BatchOTq FS.Growing CertifiedHash CertifiedPartyUniform
open Turing.MultiTapeTM ComputableInPolyTime

variable (R : Row)

private def kindIndex := Fintype.equivFin ForeignSeed.Kind

private def argMax (k : ℕ) :=
  BitCode.supWidth kindIndex (RegevGates.argCode (params R k))

private theorem argMax_ppt : ComputableInPolyTime (argMax R) encUnary encUnary :=
  maxWidth_ppt (A := fun k i => RegevGates.argCode (params R k) (kindIndex.symm i))
    (fun i => RegevGates.argWidth R (kindIndex.symm i))

def dims (Sid : Type) [Session Sid] :
    CertifiedFixed.Widths (params R) (Session.wire (Sid := Sid)).enc (RegevGates.coord R) where
  input k := (Session.wire (Sid := Sid)).width + argMax R k
  output k := GlobalLayout.answerBits (params R k)
  field k := max 1 (max ((Session.wire (Sid := Sid)).width + argMax R k)
    (GlobalLayout.answerBits (params R k)))
  address k d := by
    have h := BitCode.le_supWidth kindIndex (RegevGates.argCode (params R k)) d.2
    change (RegevGates.coord R k d.2).addressWidth ≤ argMax R k at h
    rcases d with ⟨_ | _, i⟩ <;> dsimp only at h
    · simp only [domainAddressWidth, Bool.false_eq_true, ite_false]
      omega
    · simp only [domainAddressWidth, ite_true, Coordinates.withSession]
      omega
  result := RegevField.reply_le R
  modulus k d := by
    have h := BitCode.le_supWidth kindIndex (RegevGates.argCode (params R k)) d.2
    change (RegevGates.coord R k d.2).addressWidth ≤ argMax R k at h
    have hb : (RegevGates.coord R k d.2).replyWidth ≤ GlobalLayout.answerBits (params R k) :=
      RegevField.reply_le R k d.2
    rcases d with ⟨_ | _, i⟩ <;> dsimp only at h hb
    · simp only [domainWidth, Bool.false_eq_true, ite_false, Coordinates.fieldWidth]
      omega
    · simp only [domainWidth, ite_true, Coordinates.withSession, Coordinates.fieldWidth]
      omega
  ipoly := (unary_add' (const (Session.wire (Sid := Sid)).width) (argMax_ppt R)).polynomiallyBounded
  opoly := (RegevRateWidths.answer R).polynomiallyBounded
  fpoly := (unary_max.comp ((const 1).prod (unary_max.comp
    ((unary_add' (const (Session.wire (Sid := Sid)).width) (argMax_ppt R)).prod
      (RegevRateWidths.answer R))))).polynomiallyBounded
  frames := (unary_add' (unary_add' (const 1) (RegevRateWidths.address R Sid))
    (RegevRateWidths.answer R)).polynomiallyBounded

end QromOT.BatchOT.Global.RegevRateDims
