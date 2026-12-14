module

public import QromOT.Security.OracleSimulation.ReceiverCore
public import QromOT.Security.OracleSimulation.PassiveBudget

/-! # Native call bounds for the corrupt-receiver controller -/

@[expose] public section

namespace QromOT.BatchOTq.Compact.ReceiverCore

open QromOT.BatchOT QromOT.BatchOTq QromOT.BatchOTq.Compact QromOT.BatchOTq.Receiver.Glue
  QromOT.BatchOTq.Receiver.Sim Cslib Cslib.Crypto.Protocols.UC Cslib.Crypto.Protocols.UC.Quantum
open OracleComp (IsQueryBounded IsCostBounded)

variable {P : Params} {V : Type} [Nonempty P.Table] [Nonempty P.Offset]

omit [Nonempty P.Table] [Nonempty P.Offset] in
private theorem oracle_bound (q : _) : IsQueryBounded (oracle (P := P) (V := V) q) 1 := by
  rcases q with op | ⟨g,l⟩
  · exact IsCostBounded.query _
  · cases g <;> exact IsCostBounded.query _

/-- A valid third flight samples one check vector and uses two bounded read rounds.
A valid fifth flight performs at most four ideal calls and one read per output. -/
theorem send_isBounded (encS : ProbComp P.EncCoins) (s : Memory P) (m : Flight P) :
    IsQueryBounded (send (V := V) encS s m)
      (max (5 * Fintype.card P.Row + Fintype.card P.Check + 4) (4 + P.n)) := by
  obtain ⟨r,η,ξ,ζ,h,oM,ph,out,rOut,pg⟩ := s
  cases ph <;> cases m <;> try exact .pure _ _
  · apply IsCostBounded.mono _ (Nat.le_max_left _ _)
    have hu := isQueryBounded_sample (spec := Ports P V) (uniform_isQueryBounded (P.Check → ZMod 2))
    exact (hu.bind fun o => (ProbOracleComp.isQueryBounded_simulate_withSamples oracle_bound
      (readReceiverF4_isBounded encS r η ξ _ _ o)).bind (m := 0) fun _ =>
        IsCostBounded.pure _ 0).mono (by omega)
  · apply IsCostBounded.mono _ (Nat.le_max_right _ _)
    rw [show 4 + P.n = 1 + (3 + P.n) by omega]
    apply (IsCostBounded.query _).bind (m := 3 + P.n)
    intro st
    split
    · rw [show 3 + P.n = 1 + (2 + P.n) by omega]
      apply (IsCostBounded.query _).bind (m := 2 + P.n)
      intro _
      rw [show 2 + P.n = 1 + (1 + P.n) by omega]
      apply (IsCostBounded.query _).bind (m := 1 + P.n)
      intro _
      apply (IsCostBounded.query _).bind (m := P.n)
      intro o
      split
      · exact ((ProbOracleComp.isQueryBounded_simulate_withSamples oracle_bound
          (readReceiverF6_isBounded r ζ _ oM _)).bind (m := 0) fun _ => IsCostBounded.pure _ 0)
      · exact .pure _ _
    · exact .pure _ _

variable [Nonempty P.Salt] [Nonempty P.OutSalt]

/-- Initialization costs one draw of encryption coins per row and seven uniform draws.
The common bound also covers every coherent, network, and ideal activation. -/
theorem controller_isBounded {encS : ProbComp P.EncCoins} {c : ℕ} (hc : IsQueryBounded encS c) :
    (controller encS).IsBounded
      (max (Fintype.card P.Row * c + 7)
        (max (5 * Fintype.card P.Row + Fintype.card P.Check + 4) (4 + P.n))) := by
  have u := uniform_isQueryBounded
  have hξ : IsQueryBounded (rowsPart P encS).coinS (Fintype.card P.Row * c + 2) :=
    ((u _).bind fun _ => (u _).bind fun _ => (samplePi_isQueryBounded (ι := P.Row) hc).bind
      (m := 0) fun _ => IsCostBounded.pure _ 0).mono (by omega)
  refine ⟨((u _).bind fun _ => (u _).bind fun _ => hξ.bind fun _ => (u _).bind fun _ =>
    (u _).bind fun _ => (u _).bind fun _ => IsCostBounded.pure _ 0).mono (by omega), ?_⟩
  intro q s
  rcases q with p | q
  · exact .pure _ _
  · cases q with
    | deliver i =>
      simp only [controller, StateT.run, net]
      split
      · split
        · exact ((OracleComp.isCostBounded_map_iff _ _ _).mpr (send_isBounded _ _ _)).mono
            (Nat.le_max_right _ _)
        · exact .pure _ _
      · exact .pure _ _
    | read i => exact .pure _ _
    | inject i m =>
      simp only [controller, StateT.run, net]
      split
      · exact .pure _ _
      · exact ((OracleComp.isCostBounded_map_iff _ _ _).mpr (send_isBounded _ _ _)).mono
          (Nat.le_max_right _ _)
    | ro g =>
      cases g with
      | mainQuery =>
        exact ((IsCostBounded.query _).bind (m := 0) fun _ => IsCostBounded.pure _ 0).mono (by omega)
      | bindQuery =>
        simp only [controller, StateT.run, net]
        split
        · exact ((IsCostBounded.query _).bind (m := 0) fun _ => IsCostBounded.pure _ 0).mono (by omega)
        · exact ((IsCostBounded.query _).bind fun _ =>
            (IsCostBounded.query _).bind (m := 0) fun _ => IsCostBounded.pure _ 0).mono (by omega)

/-- The composed simulator charges up to three device operations per imported oracle call.
Its native operation count includes the private row sampler and every ideal query. -/
theorem simRc_isBounded {encS : ProbComp P.EncCoins} {c : ℕ} (hc : IsQueryBounded encS c) :
    (simRc encS).IsBounded ((max (Fintype.card P.Row * c + 7)
      (max (5 * Fintype.card P.Row + Fintype.card P.Check + 4) (4 + P.n))) * 4 + 3) := by
  let := mainNonempty P
  let := mainDecEq P
  have hm := compressedRO_bound P.Val (decode P.Addr) (mainEnc P)
  have hb := compressedRO_bound (fun _ : P.Packet => BitVec P.wb) (decode P.Packet) (bindEnc P)
  have hp := QMachine.Parallel.isBounded_of_bounds (A := compressedMain P) (B := compressedBind P)
    (a₀ := 0) (b₀ := 0) (.pure _ _) (.pure _ _) hm.2 hb.2
  exact (controller_isBounded hc).comp (keepRight_bound _ (FLend P) (FSpec P) hp)

end QromOT.BatchOTq.Compact.ReceiverCore
