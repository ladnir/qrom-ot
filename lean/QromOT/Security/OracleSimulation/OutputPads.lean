module

public import QromOT.Security.Passive.Outer
public import QromOT.Protocol.Interactive.Reads

/-!
# Read schedule for the passive key reduction's output pads

The eager reduction defines its pads from a complete main table. One read fixes the tweak.
The resulting field element determines at most two output-hash addresses per output position.
-/

@[expose] public section

namespace QromOT.BatchOTq.Compact

open QromOT.BatchOT Cslib Cslib.Crypto.Protocols.UC

variable {P : Params}

/-- The output pads require one address per position and branch after the tweak is known. -/
def padAddresses (c : SendCoins P) (ab : P.OutSeed) (Δ : P.L) : Finset P.Addr :=
  Finset.univ.image fun v : Fin P.n × ZMod 2 =>
    (⟨.out, (c.ζ, v.1, v.2, lam P.π Δ v.2 (mix (P.outRow ab v.1) c.r))⟩ : P.Addr)

theorem padAddresses_card_le (c : SendCoins P) (ab : P.OutSeed) (Δ : P.L) :
    (padAddresses c ab Δ).card ≤ P.n * 2 := by
  simpa [padAddresses, Fintype.card_prod] using Finset.card_image_le
    (s := (Finset.univ : Finset (Fin P.n × ZMod 2)))
    (f := fun v => (⟨.out, (c.ζ, v.1, v.2, lam P.π Δ v.2 (mix (P.outRow ab v.1) c.r))⟩ : P.Addr))

/-- Any default table suffices, since all entries inspected by the final computation are read. -/
noncomputable def readPads {V : Type} (dflt : P.Table) (c : SendCoins P)
    (ρ : P.Seed) (ab : P.OutSeed) : ProbOracleComp (ROPorts P V) (Fin P.n → ZMod 2 → P.M) :=
  readEval dflt {⟨.tweakExp, ρ⟩} (fun T => padAddresses c ab (Sender.delta T c ρ))
    fun T => Passive.tablePad T c ρ ab

/-- The two rounds of classical reads produce exactly the eager reduction's output pads. -/
theorem runFrom_readPads {V ι : Type} {I : ι → Type} {M : Machine I (ROPorts P V)}
    {T : P.Table} {Hb : P.BindTable} {s : M.State} (h : AnswersReads M T Hb s)
    (dflt : P.Table) (c : SendCoins P) (ρ : P.Seed) (ab : P.OutSeed) :
    M.runFrom (readPads dflt c ρ ab) s = pure (Passive.tablePad T c ρ ab, s) := by
  apply runFrom_readEval h
  · intro T' ha
    rw [delta_congr c ρ (ha _ (Finset.mem_singleton_self _))]
  · intro T' h₁ h₂
    funext j b
    have hΔ := delta_congr c ρ (h₁ _ (Finset.mem_singleton_self _))
    simp only [Passive.tablePad, hΔ]
    exact h₂ _ (Finset.mem_image_of_mem _ (Finset.mem_univ (j,b)))

open OracleComp (IsQueryBounded IsCostBounded)

/-- Reading a list has one classical oracle call per address, including duplicates. -/
theorem readList_isBounded {V : Type} (xs : List P.Addr) (dflt : P.Table) :
    IsQueryBounded (readList (V := V) xs dflt) xs.length := by
  induction xs generalizing dflt with
  | nil => exact .pure _ _
  | cons a xs ih =>
    unfold readList
    have hq : IsQueryBounded (readMain (V := V) a) 1 := IsCostBounded.query _
    simpa [Nat.add_comm] using (hq.bind fun v => ih (Function.update dflt a v))

/-- A two-round read schedule adds the two round sizes; the second can depend on the first. -/
theorem readEval_isBounded {V β : Type} (dflt : P.Table) (S : Finset P.Addr)
    (U : P.Table → Finset P.Addr) (g : P.Table → β) (k : ℕ) (h : ∀ t, (U t).card ≤ k) :
    IsQueryBounded (readEval (V := V) dflt S U g) (S.card + k) := by
  have hset (s : Finset P.Addr) (t : P.Table) :
      IsQueryBounded (readSet (V := V) s t) s.card := by
    simpa only [readSet, readOrder_length] using readList_isBounded (V := V) (readOrder s) t
  unfold readEval
  refine (hset S dflt).bind fun t => ?_
  exact ((hset (U t) t).bind (m := 0) fun _ => .pure _ 0).mono (by simpa using h t)

/-- One tweak lookup and at most two output-hash lookups per OT. -/
theorem readPads_isBounded {V : Type} (dflt : P.Table) (c : SendCoins P)
    (ρ : P.Seed) (ab : P.OutSeed) :
    IsQueryBounded (readPads (V := V) dflt c ρ ab) (1 + P.n * 2) := by
  unfold readPads
  simpa only [Finset.card_singleton] using readEval_isBounded (V := V) dflt
    {⟨.tweakExp, ρ⟩} (fun T => padAddresses c ab (Sender.delta T c ρ))
    (fun T => Passive.tablePad T c ρ ab) (P.n * 2) (fun _ => padAddresses_card_le _ _ _)

end QromOT.BatchOTq.Compact
