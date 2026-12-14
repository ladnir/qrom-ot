module

public import QromOT.Security.OracleSimulation.PassiveReads
public import QromOT.Security.OracleSimulation.ReceiverPhase
public import QromOT.Security.OracleSimulation.Writes
public import QromOT.Security.Receiver.Glue

/-! # Finite reads and the packet-hash overwrite of the corrupt-receiver simulator -/

@[expose] public section

namespace QromOT.BatchOTq.Compact

open QromOT.BatchOT QromOT.BatchOTq QromOT.BatchOTq.Receiver.Glue
  QromOT.BatchOTq.Receiver.Sim QromOT.BatchOTq.Receiver.HiddenSpike
  Cslib Cslib.Quantum Cslib.Crypto.Protocols.UC Cslib.Crypto.Protocols.UC.Quantum
open Cslib.Quantum.CompressedOracle Cslib.Crypto.Protocols.UC.Quantum.RoutedOracle

variable {P : Params} {V : Type}

/-- One bit-tag read per check, indexed using the check-expansion response. -/
def receiverTagCells (r : P.Row → P.L) (η : P.Salt) (ρ : P.Seed) (T : P.Table) : Finset P.Addr :=
  Finset.univ.image fun j : P.Check =>
    (⟨.bit, (η, ρ, j, P.π (xj r T ρ j), xj r T ρ j)⟩ : P.Addr)

private theorem receiverTagCells_congr (r : P.Row → P.L) (η : P.Salt) (ρ : P.Seed)
    {T T' : P.Table} (h : T'.checkExp ρ = T.checkExp ρ) :
    receiverTagCells r η ρ T' = receiverTagCells r η ρ T := by
  simp only [receiverTagCells, xj, columns_congr ρ h]

private theorem receiverTags_congr (r : P.Row → P.L) (η : P.Salt) (ρ : P.Seed)
    (o : P.Check → ZMod 2) {T T' : P.Table} (h : T'.checkExp ρ = T.checkExp ρ)
    (hr : ∀ a ∈ receiverTagCells r η ρ T, T' a = T a) :
    tagsO r η T' o ρ = tagsO r η T o ρ := by
  have hx : xj r T' ρ = xj r T ρ := by
    funext j
    simp only [xj, columns_congr ρ h]
  funext j v
  simp only [tagsO, hx]
  split
  · rename_i hv
    subst v
    exact hr _ (Finset.mem_image_of_mem _ (Finset.mem_univ j))
  · rfl

private theorem rowsPart_pkt_congr [Nonempty P.Offset] (encS : ProbComp P.EncCoins)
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
  have hk : ∀ i, Sender.key T' f1 i = Sender.key T f1 i := fun i => by
    funext a
    have hF : T'.addrF i a ((f1 i).2 (a+1) + T.addrH i a (f1 i).1 ((f1 i).2 a)) =
      T.addrF i a ((f1 i).2 (a+1) + T.addrH i a (f1 i).1 ((f1 i).2 a)) :=
      h₂ _ (Finset.mem_image_of_mem _ (Finset.mem_univ (i,a)))
    simp only [Sender.key, Params.openKey, hH, hF]
  have hu : univCt T' f1 r ρ = univCt T f1 r ρ := by
    funext _ _ _ _
    simp only [univCt, hs, hsh, hk, Params.Table.gamma, ht]
  simp only [rowsPart, hu]

section Reads

variable [Nonempty P.Table]

/-- Construct the actual simulated fourth flight for the concrete rows part. The first
round reads the row headers, shared setup and two expansions. The second reads the
dependent key and tag addresses. Opposite tags come from the independent slice. -/
noncomputable def readReceiverF4 [Nonempty P.Offset] (encS : ProbComp P.EncCoins)
    (r : P.Row → P.L) (η : P.Salt) (ξ : RCoin P) (f1 : P.Flight1) (ρ : P.Seed)
    (o : P.Check → ZMod 2) : ProbOracleComp (ROPorts P V) P.Flight4 :=
  readEval dfltTable (packetReads f1 ∪ tagReads ρ)
    (fun T => packetReads₂ f1 T ∪ receiverTagCells r η ρ T)
    (fun T => ((rowsPart P encS).pkt T r η ξ f1 ρ, tagsO r η T o ρ))

theorem runFrom_readReceiverF4 [Nonempty P.Offset] {ι : Type} {I : ι → Type}
    {M : Machine I (ROPorts P V)} {T : P.Table} {Hb : P.BindTable} {s : M.State}
    (hr : AnswersReads M T Hb s) (encS : ProbComp P.EncCoins)
    (r : P.Row → P.L) (η : P.Salt) (ξ : RCoin P) (f1 : P.Flight1) (ρ : P.Seed)
    (o : P.Check → ZMod 2) :
    M.runFrom (readReceiverF4 encS r η ξ f1 ρ o) s =
      pure (((rowsPart P encS).pkt T r η ξ f1 ρ, tagsO r η T o ρ), s) := by
  apply runFrom_readEval hr
  · intro T' h
    have hp := packetReads₂_congr f1 (fun a ha => h a (Finset.mem_union_left _ ha))
    have ht := receiverTagCells_congr r η ρ (T' := T') (T := T) (h _
      (Finset.mem_union_right _ (by simp [tagReads])))
    rw [hp, ht]
  · intro T' h₁ h₂
    exact Prod.ext (rowsPart_pkt_congr encS r η ξ f1 ρ
      (fun a ha => h₁ a (Finset.mem_union_left _ ha))
      (fun a ha => h₂ a (Finset.mem_union_left _ ha))
      (h₁ _ (Finset.mem_union_right _ (by simp [tagReads]))))
      (receiverTags_congr r η ρ o (h₁ _ (Finset.mem_union_right _ (by simp [tagReads])))
        (fun a ha => h₂ a (Finset.mem_union_right _ ha)))

/-- The output pads used by the receiver simulator, one known slot per output. -/
def receiverOutCells (r : P.Row → P.L) (ζ : P.OutSalt) (f5 : P.Flight5) : Finset P.Addr :=
  Finset.univ.image fun j : Fin P.n => (⟨.out, (ζ, j, P.π (yj r f5 j), yj r f5 j)⟩ : P.Addr)

/-- Once the ideal receiver delivers `v`, read precisely the selected cells for flight six. -/
noncomputable def readReceiverF6 (r : P.Row → P.L) (ζ : P.OutSalt) (f5 : P.Flight5)
    (oM : Fin P.n → P.M) (v : P.Output) : ProbOracleComp (ROPorts P V) P.Flight6 :=
  readEval dfltTable (receiverOutCells r ζ f5) (fun _ => ∅) (fun T => (ζ, simF6 r ζ T f5 oM v))

theorem runFrom_readReceiverF6 {ι : Type} {I : ι → Type} {M : Machine I (ROPorts P V)}
    {T : P.Table} {Hb : P.BindTable} {s : M.State} (hr : AnswersReads M T Hb s)
    (r : P.Row → P.L) (ζ : P.OutSalt) (f5 : P.Flight5) (oM : Fin P.n → P.M) (v : P.Output) :
    M.runFrom (readReceiverF6 r ζ f5 oM v) s = pure ((ζ, simF6 r ζ T f5 oM v), s) := by
  apply runFrom_readEval hr
  · intro _ _; rfl
  · intro T' h _
    have hout : ∀ j, T'.out ζ j (P.π (yj r f5 j)) (yj r f5 j) =
        T.out ζ j (P.π (yj r f5 j)) (yj r f5 j) :=
      fun j => h _ (Finset.mem_image_of_mem _ (Finset.mem_univ j))
    refine Prod.ext rfl ?_
    funext j a
    simp only [simF6, hout]

end Reads

open OracleComp (IsQueryBounded)

/-- The two rounds for flight four use at most five reads per row, one per check, and three
additional reads for the shared setup, check expansion, and tweak expansion. -/
theorem readReceiverF4_isBounded [Nonempty P.Table] [Nonempty P.Offset]
    (encS : ProbComp P.EncCoins) (r : P.Row → P.L) (η : P.Salt) (ξ : RCoin P) (f1 : P.Flight1)
    (ρ : P.Seed) (o : P.Check → ZMod 2) :
    IsQueryBounded (readReceiverF4 (V := V) encS r η ξ f1 ρ o)
      (5 * Fintype.card P.Row + Fintype.card P.Check + 3) := by
  have htags : (tagReads (P := P) ρ).card ≤ 2 :=
    (Finset.card_insert_le _ _).trans (by simp)
  have hfirst := (Finset.card_union_le (packetReads f1) (tagReads ρ)).trans
    (Nat.add_le_add (packetReads_card_le f1) htags)
  unfold readReceiverF4
  apply (readEval_isBounded _ _ _ _ (2 * Fintype.card P.Row + Fintype.card P.Check) ?_).mono
  · omega
  · intro T
    exact (Finset.card_union_le _ _).trans (Nat.add_le_add (packetReads₂_card_le _ _)
      (Finset.card_image_le.trans (by simp)))

/-- The delivered output uses at most one main-table cell per component. -/
theorem readReceiverF6_isBounded [Nonempty P.Table] (r : P.Row → P.L) (ζ : P.OutSalt)
    (f5 : P.Flight5) (oM : Fin P.n → P.M) (v : P.Output) :
    IsQueryBounded (readReceiverF6 (V := V) r ζ f5 oM v) P.n := by
  unfold readReceiverF6
  apply (readEval_isBounded _ _ _ _ 0 (by simp)).mono
  exact (Nat.add_zero _).le.trans (Finset.card_image_le.trans (by simp))

/-- The hash program retained after flight four consists of one packet and its digest. -/
def receiverBindWrite (pkt : P.Packet) (h : BitVec P.wb) (x : P.Packet) : Option (BitVec P.wb) :=
  if x = pkt then some h else none

/-- The local digest XOR after a routed query implements simSend's exact hash overwrite. -/
theorem receiverBindWrite_gate (pkt : P.Packet) (h : BitVec P.wb) (Hb : P.BindTable) :
    xorGate (writeAnswer (bindEnc P) (decode P.Packet) (receiverBindWrite pkt h)) *
      xorGate (typedTableAnswer (bindEnc P) (routedAddr (decode P.Packet)
        (fun x => (receiverBindWrite pkt h x).isSome)) Hb) =
      xorGate (bindFun P (Function.update Hb pkt h)) := by
  rw [write_gate, ← bind_gate_eq, routedAddr_false]
  congr 2
  funext x
  by_cases hx : x = pkt <;> simp [receiverBindWrite, Function.update, hx]

end QromOT.BatchOTq.Compact
