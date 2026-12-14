import EchoOT.BatchOT.Global.M6HonestQPTAddresses
import EchoOT.BatchOT.Global.M6SimQPTSparseSchedule

/-! # Polynomial-size address enumerations for the corrupt-receiver schedule -/

noncomputable section
namespace EchoOT.BatchOT.Global.M6SimQPT

open EchoOT.BatchOTq Compact Receiver.Sim Receiver.HiddenSpike

variable {P : Params}

def keysFirst (K : P.Flight1) (ρ : P.Seed) : List P.Addr :=
  M6HonestQPTAddresses.packet K ++ M6HonestQPTAddresses.tag ρ

theorem keysFirst_eq (K : P.Flight1) (ρ : P.Seed) :
    (keysFirst K ρ).toFinset = packetReads K ∪ tagReads ρ := by
  rw [keysFirst, List.toFinset_append, M6HonestQPTAddresses.packet_eq, M6HonestQPTAddresses.tag_eq]

def keysSecond (idx : P.Check ≃ Fin (Fintype.card P.Check))
    (r : P.Row → P.L) (η : P.Salt) (K : P.Flight1) (ρ : P.Seed) (T : P.Table) : List P.Addr :=
  M6HonestQPTAddresses.packet₂ K T ++
    (List.finRange (Fintype.card P.Check)).map fun k =>
      let j := idx.symm k
      let x := xj r T ρ j
      ⟨.bit,(η,ρ,j,P.π x,x)⟩

theorem keysSecond_eq (idx : P.Check ≃ Fin (Fintype.card P.Check))
    (r : P.Row → P.L) (η : P.Salt) (K : P.Flight1) (ρ : P.Seed) (T : P.Table) :
    (keysSecond idx r η K ρ T).toFinset = packetReads₂ K T ∪ receiverTagCells r η ρ T := by
  rw [keysSecond, List.toFinset_append, M6HonestQPTAddresses.packet₂_eq]
  congr 1
  ext z
  simp only [List.mem_toFinset, List.mem_map, List.mem_finRange, true_and, receiverTagCells,
    Finset.mem_image, Finset.mem_univ]
  exact ⟨fun ⟨k,h⟩ => ⟨idx.symm k,h⟩, fun ⟨j,h⟩ => ⟨idx j,by simpa using h⟩⟩

def correctionReads (r : P.Row → P.L) (ζ : P.OutSalt) (f5 : P.Flight5) : List P.Addr :=
  (List.finRange P.n).map fun j =>
    let y := yj r f5 j
    ⟨.out,(ζ,j,P.π y,y)⟩

theorem correctionReads_eq (r : P.Row → P.L) (ζ : P.OutSalt) (f5 : P.Flight5) :
    (correctionReads r ζ f5).toFinset = receiverOutCells r ζ f5 := by
  ext z
  simp [correctionReads,receiverOutCells]

end EchoOT.BatchOT.Global.M6SimQPT
