import QromOT.Grouped.Parameters
/-! # Binary and four-way authenticated batch OT -/
noncomputable section
namespace QromOT.BatchOT.Grouped.Shape.Encoding
open Cslib Cslib.Quantum Cslib.Crypto.Protocols.UC Cslib.Crypto.Protocols.UC.Quantum
open Cslib.Crypto.Protocols.UC.Quantum.ProgrammableRO (State)
open QromOT.BatchOTq
set_option synthInstance.maxSize 2400
set_option maxHeartbeats 900000
variable {P : Params} {S : Shape P}


instance binary_local (P : Params) : LocalCodec (binary P).codec := direct_local _
instance binary_data (P : Params) : Nonempty (binary P).D := ⟨fun _ => 0⟩
instance binary_coins (P : Params) : Nonempty (binary P).codec.Random := ⟨()⟩

variable {Sid : Type} [Fintype Sid] [DecidableEq Sid] [Nonempty P.OutSeed]
    [Nonempty {δ : P.L // P.π δ = 1}] [Nonempty P.Salt] [Nonempty P.OutSalt]
    [Nonempty P.Offset] [Nonempty P.RowPub] [Nonempty P.Seed] [Nonempty (CheckSlice P)]
    (sid : Sid) (enc : ProbComp P.EncCoins) (key : ProbComp P.KeyCoins)
    (H : Receiver.Rows.RowHiding P) (law : enc.eval = P.encLaw)
    (both : Passive.BothTails P H) (D : P.Sound) {sec : ℕ}

include law both in
theorem binary_reduction [∀ x, Nonempty ((binary P).Value x)]
    (E : (binary P).Encoding Sid) (a : Dimensions (binary P) D sec) :
    E.Reduction sid enc key H D.s sec := by
  intro AQ AR LA A
  exact of_dimensions E sid enc key H (Transcript.seed_binary P) law both D a (binaryTranslation P) A

variable {G U : Type} [Fintype G] [DecidableEq G] [Fintype U] [DecidableEq U]
  (idx : G × Fin 2 ≃ P.Row) (e : P.Pad ≃+ Layout.Pad U) (eG : G ≃ Fin (Fintype.card G))
  (eC : P.Check ≃ Fin (Fintype.card P.Check))

instance four_local : LocalCodec (four P idx e eG eC).codec := masked_local _ _
instance four_data : Nonempty (four P idx e eG eC).D := ⟨(0,0)⟩
instance four_coins : Nonempty (four P idx e eG eC).codec.Random :=
  ⟨(0 : P.L)⟩

include law both in
theorem four_reduction [∀ x, Nonempty ((four P idx e eG eC).Value x)]
    (E : (four P idx e eG eC).Encoding Sid) (a : Dimensions (four P idx e eG eC) D sec) :
    E.Reduction sid enc key H D.s sec := by
  intro AQ AR LA A
  exact of_dimensions E sid enc key H (Transcript.seed_four P idx e eG eC) law both D a
    (fourTranslation idx e eG eC) A

end QromOT.BatchOT.Grouped.Shape.Encoding
