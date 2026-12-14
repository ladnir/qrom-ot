import QromOT.Protocol.Interactive.Reads

/-! The classical read sequence uses the lexicographic order of encoded addresses. -/
namespace QromOT.BatchOTq
open QromOT.BatchOT

theorem overlay_readOrder {P : Params} (S : Finset P.Addr) (t u : P.Table) :
    overlay (readOrder S) t u = overlay S.toList t u := by
  funext x
  simp only [overlay, (readOrder_perm S).mem_iff]

end QromOT.BatchOTq
