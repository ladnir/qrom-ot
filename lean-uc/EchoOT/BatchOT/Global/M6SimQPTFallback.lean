import EchoOT.BatchOT.Global.M6SimQPTSparseNative

/-! # Explicit table defaults on the simulator's sparse read programs -/

noncomputable section
set_option backward.isDefEq.respectTransparency false
namespace EchoOT.BatchOT.Global.M6SimQPT

open Cslib Cslib.Probability Cslib.Crypto.Protocols.UC Cslib.Crypto.Protocols.UC.Quantum
open EchoOT.BatchOTq Compact Receiver.Glue Receiver.Sim Receiver.HiddenSpike

variable {P : Params} {V : Type}

def receiverF4With [Nonempty P.Offset] (default : P.Table) (encS : ProbComp P.EncCoins)
    (r : P.Row → P.L) (η : P.Salt) (ξ : RCoin P) (f1 : P.Flight1) (ρ : P.Seed)
    (o : P.Check → ZMod 2) : ProbOracleComp (ROPorts P V) P.Flight4 :=
  readEval default (packetReads f1 ∪ tagReads ρ)
    (fun T => packetReads₂ f1 T ∪ receiverTagCells r η ρ T)
    (fun T => ((rowsPart P encS).pkt T r η ξ f1 ρ, tagsO r η T o ρ))

def receiverF6With (default : P.Table) (r : P.Row → P.L) (ζ : P.OutSalt) (f5 : P.Flight5)
    (oM : Fin P.n → P.M) (v : P.Output) : ProbOracleComp (ROPorts P V) P.Flight6 :=
  readEval default (receiverOutCells r ζ f5) (fun _ => ∅) (fun T => (ζ, simF6 r ζ T f5 oM v))

private theorem packetTweakCongr [Nonempty P.Offset] (encS : ProbComp P.EncCoins)
    (r : P.Row → P.L) (η : P.Salt) (ξ : RCoin P) (f1 : P.Flight1) (ρ : P.Seed)
    {T T' : P.Table} (h₁ : ∀ a ∈ packetReads f1, T' a = T a)
    (h₂ : ∀ a ∈ packetReads₂ f1 T, T' a = T a) (ht : T'.tweakExp ρ = T.tweakExp ρ) :
    (rowsPart P encS).pkt T' r η ξ f1 ρ = (rowsPart P encS).pkt T r η ξ f1 ρ := by
  have hs : ∀ i, T'.setup i = T.setup i := fun i =>
    h₁ _ (Finset.mem_union_left _ (Finset.mem_union_left _
      (Finset.mem_image_of_mem _ (Finset.mem_univ i))))
  have hsh : T'.shared = T.shared := h₁ _ (Finset.mem_union_left _ (Finset.mem_union_right _
    (Finset.mem_singleton_self _)))
  have hH : ∀ i a, T'.addrH i a (f1 i).1 ((f1 i).2 a) = T.addrH i a (f1 i).1 ((f1 i).2 a) :=
    fun i a => h₁ _ (Finset.mem_union_right _ (Finset.mem_image_of_mem _ (Finset.mem_univ (i,a))))
  have hk : ∀ i, Sender.key T' f1 i = Sender.key T f1 i := by
    intro i
    funext a
    have hF : T'.addrF i a ((f1 i).2 (a+1) + T.addrH i a (f1 i).1 ((f1 i).2 a)) =
      T.addrF i a ((f1 i).2 (a+1) + T.addrH i a (f1 i).1 ((f1 i).2 a)) :=
      h₂ _ (Finset.mem_image_of_mem _ (Finset.mem_univ (i,a)))
    simp only [Sender.key, Params.openKey, hH, hF]
  have hu : univCt T' f1 r ρ = univCt T f1 r ρ := by
    funext _ _ _ _
    simp only [univCt, hs, hsh, hk, Params.Table.gamma, ht]
  simp only [rowsPart, hu]

/-- Canonically answered reads make the explicit default immaterial, including
the address computation after the first batch. -/
theorem runFrom_receiverF4With [Nonempty P.Offset] {ι : Type} {I : ι → Type}
    {M : Machine I (ROPorts P V)} {T : P.Table} {Hb : P.BindTable} {s : M.State}
    (hr : AnswersReads M T Hb s) (default : P.Table) (encS : ProbComp P.EncCoins)
    (r : P.Row → P.L) (η : P.Salt) (ξ : RCoin P) (f1 : P.Flight1) (ρ : P.Seed)
    (o : P.Check → ZMod 2) :
    M.runFrom (receiverF4With default encS r η ξ f1 ρ o) s =
      pure (((rowsPart P encS).pkt T r η ξ f1 ρ, tagsO r η T o ρ),s) := by
  apply runFrom_readEval hr
  · intro T' h
    have hcheck : T'.checkExp ρ = T.checkExp ρ :=
      h _ (Finset.mem_union_right _ (by simp [tagReads]))
    rw [packetReads₂_congr f1 (fun a ha => h a (Finset.mem_union_left _ ha))]
    simp only [receiverTagCells, xj, columns_congr ρ hcheck]
  · intro T' h₁ h₂
    apply Prod.ext
    · exact packetTweakCongr encS r η ξ f1 ρ
        (fun a ha => h₁ a (Finset.mem_union_left _ ha))
        (fun a ha => h₂ a (Finset.mem_union_left _ ha))
        (h₁ _ (Finset.mem_union_right _ (by simp [tagReads])))
    · have hcheck : T'.checkExp ρ = T.checkExp ρ :=
        h₁ _ (Finset.mem_union_right _ (by simp [tagReads]))
      have hx : xj r T' ρ = xj r T ρ := by
        funext j
        simp only [xj, columns_congr ρ hcheck]
      funext j v
      simp only [tagsO,hx]
      split
      · rename_i hv
        subst v
        exact h₂ _ (Finset.mem_union_right _ (Finset.mem_image_of_mem _ (Finset.mem_univ j)))
      · rfl

theorem runFrom_receiverF6With {ι : Type} {I : ι → Type}
    {M : Machine I (ROPorts P V)} {T : P.Table} {Hb : P.BindTable} {s : M.State}
    (hr : AnswersReads M T Hb s) (default : P.Table) (r : P.Row → P.L) (ζ : P.OutSalt)
    (f5 : P.Flight5) (oM : Fin P.n → P.M) (v : P.Output) :
    M.runFrom (receiverF6With default r ζ f5 oM v) s =
      pure ((ζ, simF6 r ζ T f5 oM v),s) := by
  apply runFrom_readEval hr
  · intro _ _; rfl
  · intro T' h _
    have hout : ∀ j, T'.out ζ j (P.π (yj r f5 j)) (yj r f5 j) =
        T.out ζ j (P.π (yj r f5 j)) (yj r f5 j) :=
      fun j => h _ (Finset.mem_image_of_mem _ (Finset.mem_univ j))
    refine Prod.ext rfl ?_
    funext j a
    simp only [simF6, hout]

end EchoOT.BatchOT.Global.M6SimQPT
