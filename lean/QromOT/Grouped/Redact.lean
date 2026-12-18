module

public import QromOT.Grouped.Heads
public import QromOT.Algebra.Passive.Steps

/-! # The packet with the discarded tails replaced -/

@[expose] public noncomputable section
namespace QromOT.BatchOT.Grouped

open QromOT.BatchOTq.Receiver.Rows

variable {P : Params} (H : RowHiding P)

/-- Both tail switches on a head use independent replacement coins. -/
def redact (keep : ZMod 2 → Bool) (v : ZMod 2 → H.Tail) (ct : P.RowCt) : P.RowCt :=
  let x := if keep 1 then ct else H.replaceTail 1 ct (v 1)
  if keep 0 then x else H.replaceTail 0 x (v 0)

theorem redact_eq (both : Passive.BothTails P H) (keep : ZMod 2 → Bool)
    (v : ZMod 2 → H.Tail) (A : P.RowPub) (U : P.SharedPub) (k : ZMod 2 → P.Key)
    (μ μ' : ZMod 2 → P.L) (D : ZMod 2 → P.Offset) (e : P.EncCoins)
    (he : ∀ b, keep b = true → μ b = μ' b) :
    redact H keep v (P.encrypt A U k μ D e) = redact H keep v (P.encrypt A U k μ' D e) := by
  cases h0 : keep 0 <;> cases h1 : keep 1 <;> simp only [redact,h0,h1,Bool.false_eq_true,
    ↓reduceIte]
  · exact both _ _ _ _ _ _ _ _ _
  · exact H.replace_label _ _ _ _ _ _ _ _ _ (by simpa using he 1 h1)
  · exact H.replace_label _ _ _ _ _ _ _ _ _ (by simpa [zmod2_add_self] using he 0 h0)
  · have eq : μ = μ' := by
      funext b
      rcases zmod2_cases b with rfl | rfl
      · exact he _ h0
      · exact he _ h1
    rw [eq]

namespace Shape

variable {S : Shape P}
abbrev Keep (S : Shape P) := S.G → S.A → Bool
abbrev Tails (S : Shape P) := S.G → S.H → ZMod 2 → H.Tail
abbrev Packed (S : Shape P) := S.G → S.A → P.L × S.codec.Extra

def packet (T : S.Table) (s : S.Sender) (k : S.First) (keep : S.Keep)
    (v : Tails H S) (p : S.Packed) : S.Body :=
  (s.salt, s.offsets 0, s.offsets 1,
    fun i h => redact H (fun b => keep i (S.tail.symm (h,b))) (v i h)
      (P.encrypt (T ⟨.matrix,i⟩) (T ⟨.shared,()⟩)
        (fun b => keys T k i (S.tail.symm (h,b)))
        (fun b => (p i (S.tail.symm (h,b))).1)
        s.offsets (s.coins i h)), fun i a => (p i a).2)

theorem packet_all (T : S.Table) (s : S.Sender) (k : S.First) (v : Tails H S) (δ : P.L) :
    packet H T s k (fun _ _ => true) v (encode T s δ) = body T s k δ := rfl

theorem packet_eq (both : Passive.BothTails P H) (T : S.Table) (s : S.Sender)
    (k : S.First) (keep : S.Keep) (v : Tails H S) (p q : S.Packed)
    (he : ∀ i a, keep i a = true → (p i a).1 = (q i a).1)
    (hex : ∀ i a, (p i a).2 = (q i a).2) :
    packet H T s k keep v p = packet H T s k keep v q := by
  refine Prod.ext rfl (Prod.ext rfl (Prod.ext rfl (Prod.ext ?_ (funext fun i => funext (hex i)))))
  funext i h
  unfold packet
  dsimp only
  apply redact_eq H both
  intro b
  exact he i (S.tail.symm (h,b))

end Shape
end QromOT.BatchOT.Grouped
