module

public import QromOT.Security.Receiver.Bind.Worlds
public import CslibFrontier.Crypto.Protocols.UC.Quantum.QueryCoupling

/-!
# Families of states over the salt, for the couplings of steps 1 and 2

Both oracle steps of the bind chain take the salt `η` as their nonce. Their untriggered relations
relate two families of states over `n : P.Salt` of one shape, `famState`: the sender `s₀` with its
salt set to `n`, one main table, a packet hash `Hbf n`, an adversary's gate `p n`, one digest coin
and one last flight of the corrupted receiver. The two sides differ only in the gate `p`.

This module proves, once for both steps, what every classical activation does to such families
(`netC_fam`, `bInput_fam`): either it replies the same for every `n` and leads to families of the
same shape, with the same `Hbf` and `p` (the sender's flight 1, whose digest is common to all `n`
by `DigestCommon`, and every call that does not send flight 4), or it fires the trigger, after which
the two sides are equal (the sender's flight 4, which resets the gate). It also proves the energy of
a coherent packet-hash query whose gates differ from one table on the salt slices only
(`bindEnergy`).

## Main results

* `bSendOn_fam`, `netC_fam`, `bInput_fam`: the classical activations on families.
* `post_net`, `post_input`: the postcondition of `HandlerCoupled` for them.
* `bindEnergy`: the energy bound with constant `2`.
-/

@[expose] public section

namespace QromOT.BatchOTq.Receiver.Bind

open QromOT.BatchOT QromOT.BatchOTq Cslib Cslib.Quantum Cslib.Crypto.Protocols.UC
  Cslib.Crypto.Protocols.UC.Quantum

variable {P : Params}

/-! ### The salt slices -/

theorem mem_saltSlice {η : P.Salt} {L : P.Packet} : L ∈ saltSlice P η ↔ L.1 = η := by
  simp [saltSlice]

theorem saltSlice_disjoint : Pairwise (Function.onFun Disjoint (saltSlice P)) := by
  intro η η' h
  refine Finset.disjoint_left.mpr fun L hL hL' => h ?_
  rw [mem_saltSlice] at hL hL'
  exact hL.symm.trans hL'

/-- Tables that agree off `D` give packet-hash functions that agree off the codes of `D`. -/
theorem bindFun_eq_of_not_mem {H H' : P.BindTable} {D : Set P.Packet} (h : ∀ L ∉ D, H' L = H L)
    (x : Fin (bits P.Packet) → Bool) (hx : x ∉ code P.Packet '' D) :
    bindFun P H' x = bindFun P H x := by
  unfold bindFun
  rcases hd : decode P.Packet x with _ | L
  · rfl
  · have hL : L ∉ D := fun hL => hx ⟨L, hL, code_of_decode_eq_some hd⟩
    simp only [h L hL]

/-- The codes of the salt slices are pairwise disjoint. -/
theorem code_saltSlice_disjoint :
    Pairwise (Function.onFun Disjoint fun η : P.Salt => code P.Packet '' ↑(saltSlice P η)) :=
  fun _ _ h => (Set.disjoint_image_iff (code P.Packet).injective).mpr
    (Finset.disjoint_coe.mpr (saltSlice_disjoint h))

/-- **The energy of a coherent packet-hash query** whose gates `G n` differ from `H` only on the
slice of `n`: at most `2² ‖v‖²`, since the slices are disjoint. -/
theorem bindEnergy (H : P.BindTable) (G : P.Salt → P.BindTable)
    (hG : ∀ n L, L ∉ saltSlice P n → G n L = H L) :
    SumSqBound (fun n => (xorGate (bindFun P (G n)) :
        Matrix (Fin (bits P.Packet + P.wb) → Bool) (Fin (bits P.Packet + P.wb) → Bool) ℂ) -
      (xorGate (bindFun P H) :
        Matrix (Fin (bits P.Packet + P.wb) → Bool) (Fin (bits P.Packet + P.wb) → Bool) ℂ)) 2 :=
  sum_norm_sq_xorGate_sub_le (bindFun P H) (fun n => bindFun P (G n))
    (fun n => code P.Packet '' ↑(saltSlice P n)) code_saltSlice_disjoint
    (fun n x hx => bindFun_eq_of_not_mem (fun L hL => hG n L hL) x hx)

/-! ### Families over the salt -/

/-- The sender `s` with its salt set to `n`. -/
def BSnd.withSalt (n : P.Salt) (s : BSnd P) : BSnd P :=
  { s with coins := { s.coins with η := n } }

/-- **A family of states over the salt**: the sender `s₀` with salt `n`, the main table `T`, the
packet hash `Hbf n`, the adversary's gate `p n`, the digest coin `dig` and the corrupted
receiver's last flight `rOut`. -/
def famState (s₀ : BSnd P) (T : P.Table) (Hbf : P.Salt → P.BindTable)
    (p : P.Salt → Option P.BindTable) (dig : Option (BitVec P.wb)) (rOut : Option (Flight P))
    (n : P.Salt) : BState P :=
  ⟨s₀.withSalt n, T, Hbf n, p n, dig, rOut⟩

/-- **The digest is common to all salts**: either it is a coin, or the packet hash at a packet with
salt `n` does not depend on `n`. -/
def DigestCommon (Hbf : P.Salt → P.BindTable) (dig : Option (BitVec P.wb)) : Prop :=
  (∃ h, dig = some h) ∨
    ∃ dg : P.Offset × P.Offset × (P.Row → P.RowCt) → BitVec P.wb, ∀ n x, Hbf n (n, x) = dg x

/-- The packet of a sender with salt `n` has salt `n`, and its other components do not depend on
the salt. -/
theorem packet_withSalt (T : P.Table) (c : SendCoins P) (n : P.Salt) (f1 : P.Flight1) :
    Sender.packet T { c with η := n } f1 = (n, (Sender.packet T c f1).2) := rfl

theorem digest_common {Hbf : P.Salt → P.BindTable} {dig : Option (BitVec P.wb)}
    (hd : DigestCommon Hbf dig) (x : P.Offset × P.Offset × (P.Row → P.RowCt)) :
    ∃ d, ∀ n, dig.getD (Hbf n (n, x)) = d := by
  rcases hd with ⟨h, rfl⟩ | ⟨dg, hdg⟩
  · exact ⟨h, fun _ => rfl⟩
  · exact ⟨dig.getD (dg x), fun n => by rw [hdg]⟩

/-- Flight 6 does not read the salt. -/
theorem flight6_withSalt (T : P.Table) (c : SendCoins P) (n : P.Salt) (msgs : P.Pairs)
    (st : P.Flight4 × P.L) (f5 : P.Flight5) :
    Sender.flight6 T { c with η := n } msgs (some st) (some f5) =
      Sender.flight6 T c msgs (some st) (some f5) := rfl

/-- **The sender on a family**: either it replies the same for every salt and its new states form
a family of the same shape (`Hbf` and the gates `p` unchanged), or it fires the trigger, and its
results do not depend on the gates. -/
theorem bSendOn_fam (tw : Bool) (s₀ : BSnd P) (T : P.Table) (Hbf : P.Salt → P.BindTable)
    (dig : Option (BitVec P.wb)) (rOut : Option (Flight P)) (hd : DigestCommon Hbf dig)
    (m : Flight P) :
    (∃ r s₀', ∀ p n, bSendOn tw (famState s₀ T Hbf p dig rOut n) m =
        (r, famState s₀' T Hbf p dig rOut n)) ∨
      ∀ pa pb n, bSendOn tw (famState s₀ T Hbf pa dig rOut n) m =
        bSendOn tw (famState s₀ T Hbf pb dig rOut n) m := by
  obtain ⟨c, msgs, ph, out⟩ := s₀
  cases ph with
  | wait1 =>
    cases m with
    | f1 f1 =>
      obtain ⟨d, hdn⟩ := digest_common hd (Sender.packet T c f1).2
      refine Or.inl ⟨some (.f2 d), ⟨c, msgs, .wait3 f1, some (.f2 d)⟩, fun p n => ?_⟩
      have h1 : (famState ⟨c, msgs, .wait1, out⟩ T Hbf p dig rOut n).digest
          (Sender.packet T { c with η := n } f1) = d := by
        rw [packet_withSalt]
        exact hdn n
      simp only [bSendOn, famState, BSnd.withSalt] at h1 ⊢
      rw [h1]
    | _ => exact Or.inl ⟨none, _, fun _ _ => rfl⟩
  | wait3 f1 =>
    cases m with
    | f3 ρ => exact Or.inr fun _ _ _ => rfl
    | _ => exact Or.inl ⟨none, _, fun _ _ => rfl⟩
  | wait5 st =>
    cases m with
    | f5 f5 =>
      cases msgs with
      | none => exact Or.inl ⟨none, _, fun _ _ => rfl⟩
      | some msgs =>
        rcases h6 : Sender.flight6 T c msgs (some st) (some f5) with _ | f6
        · refine Or.inl ⟨none, ⟨c, some msgs, .wait5 st, out⟩, fun p n => ?_⟩
          simp only [bSendOn, famState, BSnd.withSalt, flight6_withSalt, h6]
        · refine Or.inl ⟨some (.f6 f6), ⟨c, some msgs, .done, some (.f6 f6)⟩, fun p n => ?_⟩
          simp only [bSendOn, famState, BSnd.withSalt, flight6_withSalt, h6]
    | _ => exact Or.inl ⟨none, _, fun _ _ => rfl⟩
  | done => cases m <;> exact Or.inl ⟨none, _, fun _ _ => rfl⟩

/-- **A classical network call on a family**, as `bSendOn_fam`; the corrupted receiver's last
flight may change. -/
theorem netC_fam (tw : Bool) (s₀ : BSnd P) (T : P.Table) (Hbf : P.Salt → P.BindTable)
    (dig : Option (BitVec P.wb)) (rOut : Option (Flight P)) (hd : DigestCommon Hbf dig)
    (q : NetQ P) :
    (∃ r s₀' rOut', ∀ p n, netC tw q (famState s₀ T Hbf p dig rOut n) =
        (r, famState s₀' T Hbf p dig rOut' n)) ∨
      ∀ pa pb n, netC tw q (famState s₀ T Hbf pa dig rOut n) =
        netC tw q (famState s₀ T Hbf pb dig rOut n) := by
  rcases q with i | i | ⟨i, m⟩ | c
  · by_cases hi : i = 0
    · cases rOut with
      | none => exact Or.inl ⟨none, s₀, none, fun _ _ => by simp [netC, hi, famState]⟩
      | some m =>
        rcases bSendOn_fam tw s₀ T Hbf dig (some m) hd m with ⟨r, s₀', h⟩ | h
        · exact Or.inl ⟨r, s₀', some m, fun p n => by simpa [netC, hi, famState] using h p n⟩
        · exact Or.inr fun pa pb n => by simpa [netC, hi, famState] using h pa pb n
    · exact Or.inl ⟨none, s₀, rOut, fun _ _ => by simp [netC, hi]⟩
  · refine Or.inl ⟨if i = 0 then s₀.out else rOut, s₀, rOut, fun p n => ?_⟩
    simp only [netC, famState, BSnd.withSalt]
  · by_cases hi : i = 0
    · exact Or.inl ⟨none, s₀, rOut, fun _ _ => by simp [netC, hi]⟩
    · rcases bSendOn_fam tw s₀ T Hbf dig (some m) hd m with ⟨r, s₀', h⟩ | h
      · exact Or.inl ⟨r, s₀', some m, fun p n => by simpa [netC, hi, famState] using h p n⟩
      · exact Or.inr fun pa pb n => by simpa [netC, hi, famState] using h pa pb n
  · exact Or.inl ⟨none, s₀, rOut, fun _ _ => rfl⟩

/-- **A party input on a family** replies the same for every salt and leads to a family of the
same shape. -/
theorem bInput_fam (s₀ : BSnd P) (T : P.Table) (Hbf : P.Salt → P.BindTable)
    (dig : Option (BitVec P.wb)) (rOut : Option (Flight P)) (i : Fin 2) (x : BatchInput P) :
    ∃ r s₀', ∀ p n, bInput i x (famState s₀ T Hbf p dig rOut n) =
      (r, famState s₀' T Hbf p dig rOut n) := by
  by_cases hi : i = 0
  · obtain ⟨c, msgs, ph, out⟩ := s₀
    cases x with
    | send m =>
      cases msgs with
      | none => exact ⟨none, ⟨c, some m, ph, out⟩, fun _ _ => by simp [bInput, hi, famState,
          BSnd.withSalt]⟩
      | some m' => exact ⟨none, ⟨c, some m', ph, out⟩, fun _ _ => by
          simp [bInput, hi, famState, BSnd.withSalt]⟩
    | choose _ => exact ⟨none, ⟨c, msgs, ph, out⟩, fun _ _ => by simp [bInput, hi]⟩
    | query => exact ⟨none, ⟨c, msgs, ph, out⟩, fun _ _ => by simp [bInput, hi]⟩
  · exact ⟨none, s₀, fun _ _ => by simp [bInput, hi]⟩

/-! ### The postcondition of the couplings -/

variable {R : (P.Salt → BState P) → (P.Salt → BState P) → Prop}

/-- **The postcondition for a classical network call** on two families that differ only in their
gates, if the relation holds for every pair of such families. -/
theorem post_net (tw : Bool) (s₀ : BSnd P) (T : P.Table) (Hbf : P.Salt → P.BindTable)
    (pa pb : P.Salt → Option P.BindTable) (dig : Option (BitVec P.wb)) (rOut : Option (Flight P))
    (hd : DigestCommon Hbf dig)
    (hR : ∀ s₀' rOut', R (famState s₀' T Hbf pa dig rOut') (famState s₀' T Hbf pb dig rOut'))
    (q : NetQ P) :
    HandlerCoupled.Post R
      (fun n => ((Sum.inr (netC tw q (famState s₀ T Hbf pa dig rOut n)).1 :
          RoutedNetR (OTOutput P.Output) (NetR P)),
              (netC tw q (famState s₀ T Hbf pa dig rOut n)).2))
      (fun n => ((Sum.inr (netC tw q (famState s₀ T Hbf pb dig rOut n)).1 :
          RoutedNetR (OTOutput P.Output) (NetR P)),
              (netC tw q (famState s₀ T Hbf pb dig rOut n)).2))
    := by
  rcases netC_fam tw s₀ T Hbf dig rOut hd q with ⟨r, s₀', rOut', h⟩ | h
  · refine Or.inl ⟨⟨.inr r, fun n => ⟨by simp only [h pa n], by simp only [h pb n]⟩⟩, ?_⟩
    have ha : (fun n => (netC tw q (famState s₀ T Hbf pa dig rOut n)).2) =
        famState s₀' T Hbf pa dig rOut' := funext fun n => by rw [h pa n]
    have hb : (fun n => (netC tw q (famState s₀ T Hbf pb dig rOut n)).2) =
        famState s₀' T Hbf pb dig rOut' := funext fun n => by rw [h pb n]
    simp only [ha, hb]
    exact hR s₀' rOut'
  · exact Or.inr (funext fun n => by rw [h pa pb n])

/-- **The postcondition for a party input.** -/
theorem post_input (s₀ : BSnd P) (T : P.Table) (Hbf : P.Salt → P.BindTable)
    (pa pb : P.Salt → Option P.BindTable) (dig : Option (BitVec P.wb)) (rOut : Option (Flight P))
    (hR : ∀ s₀', R (famState s₀' T Hbf pa dig rOut) (famState s₀' T Hbf pb dig rOut))
    (i : Fin 2) (x : BatchInput P) :
    HandlerCoupled.Post R (fun n => bInput i x (famState s₀ T Hbf pa dig rOut n))
      (fun n => bInput i x (famState s₀ T Hbf pb dig rOut n)) := by
  obtain ⟨r, s₀', h⟩ := bInput_fam s₀ T Hbf dig rOut i x
  refine Or.inl ⟨⟨r, fun n => ⟨by simp only [h pa n], by simp only [h pb n]⟩⟩, ?_⟩
  have ha : (fun n => (bInput i x (famState s₀ T Hbf pa dig rOut n)).2) =
      famState s₀' T Hbf pa dig rOut := funext fun n => by rw [h pa n]
  have hb : (fun n => (bInput i x (famState s₀ T Hbf pb dig rOut n)).2) =
      famState s₀' T Hbf pb dig rOut := funext fun n => by rw [h pb n]
  simp only [ha, hb]
  exact hR s₀'

/-- **A classical network call of a deterministic bind world is coupled** as soon as its results
satisfy the postcondition: both activations return at once. -/
theorem coupled_net (init : ProbComp (BState P)) (tw : Bool) (q : NetQ P) (hq : ∀ c, q ≠ .ro c)
    (a b : P.Salt → BState P) {cost : ℕ}
    (h : HandlerCoupled.Post R
      (fun n => ((Sum.inr (netC tw q (a n)).1 : RoutedNetR (OTOutput P.Output) (NetR P)),
        (netC tw q (a n)).2))
      (fun n => ((Sum.inr (netC tw q (b n)).1 : RoutedNetR (OTOutput P.Output) (NetR P)),
        (netC tw q (b n)).2))) :
    GatesCoupled 2 (HandlerCoupled.Post R) cost
      (fun n => ((bindWorld P tw init).handle (.inr (.inr q))).run (a n))
      (fun n => ((bindWorld P tw init).handle (.inr (.inr q))).run (b n)) := by
  have ha : (fun n => ((bindWorld P tw init).handle (.inr (.inr q))).run (a n)) =
      fun n => pure ((Sum.inr (netC tw q (a n)).1 : RoutedNetR (OTOutput P.Output) (NetR P)),
        (netC tw q (a n)).2) :=
    funext fun n => bindWorld_handle_net init tw q hq (a n)
  have hb : (fun n => ((bindWorld P tw init).handle (.inr (.inr q))).run (b n)) =
      fun n => pure ((Sum.inr (netC tw q (b n)).1 : RoutedNetR (OTOutput P.Output) (NetR P)),
        (netC tw q (b n)).2) :=
    funext fun n => bindWorld_handle_net init tw q hq (b n)
  rw [ha, hb]
  exact .ret _ _ h

end QromOT.BatchOTq.Receiver.Bind
