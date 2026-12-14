import EchoOT.BatchOTq.Protocol.Reads

/-! The classical read sequence uses the lexicographic order of encoded addresses. -/
namespace EchoOT.BatchOTq
open EchoOT.BatchOT

theorem overlay_readOrder {P : Params} (S : Finset P.Addr) (t u : P.Table) :
    overlay (readOrder S) t u = overlay S.toList t u := by
  funext x
  simp only [overlay, (readOrder_perm S).mem_iff]

end EchoOT.BatchOTq
