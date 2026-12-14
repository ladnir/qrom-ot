import QromOT.Global.Authenticated.Real
import QromOT.Efficiency.Simulator.Link.LowerController

/-! # Elementary request discipline for the real authenticated OT -/

noncomputable section
set_option backward.isDefEq.respectTransparency false
namespace QromOT.BatchOT.Global.CertifiedRealElementary

open Cslib Cslib.Quantum Cslib.Crypto.Protocols.UC Cslib.Crypto.Protocols.UC.Quantum
open QromOT.BatchOT QromOT.BatchOTq CertifiedSimLower
open OracleComp (QueriesSatisfy)

variable {P : Params} {Sid : Type} [Session Sid] [DecidableEq Sid]
  [Nonempty P.Table] [Nonempty P.Seed] [Nonempty P.Offset] [Nonempty P.OutSeed]
  [Nonempty P.Salt] [Nonempty P.OutSalt] [Nonempty {Δ : P.L // P.π Δ = 1}]

omit [DecidableEq Sid] [Nonempty P.Table] [Nonempty P.Seed] [Nonempty P.Offset]
  [Nonempty P.OutSeed] [Nonempty P.Salt] [Nonempty P.OutSalt] [Nonempty {Δ : P.L // P.π Δ = 1}] in
theorem interpret_lowerable {Lend : Type} (sid : Sid) (q : ReceiverPhysicalTrigger.Action P) :
    QueriesSatisfy IsLowerable (ReceiverReal.interpret (Lend := Lend) sid q) := by
  rcases q with ⟨g,x⟩ | q
  · unfold ReceiverReal.interpret ReceiverReal.physicalRead ReceiverBasisRead.readWord
    apply (OracleComp.queriesSatisfy_map_iff _ _).mpr
    apply QueriesSatisfy.bind
    · exact .query (Or.inr ⟨_,rfl⟩)
    intro _
    apply QueriesSatisfy.bind
    · exact .query trivial
    intro _
    apply QueriesSatisfy.bind
    · exact .query trivial
    intro y
    apply QueriesSatisfy.bind
    · exact .query (Or.inr ⟨y,rfl⟩)
    exact fun _ => .pure _
  · exact .pure _

omit [DecidableEq Sid] [Nonempty P.Table] [Nonempty P.Seed] [Nonempty P.Offset]
  [Nonempty P.OutSeed] [Nonempty P.Salt] [Nonempty P.OutSalt] [Nonempty {Δ : P.L // P.π Δ = 1}] in
theorem program_lowerable {Lend α : Type} (sid : Sid)
    (p : ReceiverHonestProgram.Code P α) :
    QueriesSatisfy IsLowerable (ProbOracleComp.simulate (ReceiverReal.interpret (Lend := Lend) sid) p) :=
  satisfies_simulate (p := fun _ => True) (fun _ => trivial) (ReceiverReal.interpret sid)
    (fun q _ => interpret_lowerable sid q) (.of_forall (fun _ => trivial) _)

omit [DecidableEq Sid] in
theorem raw_lowerable (sid : Sid) (encS : ProbComp P.EncCoins) (keyS : ProbComp P.KeyCoins)
    (k : ℕ) (C : Finset (Fin 2)) (q) (s : (OTReal.protocol sid encS keyS k C).State) :
    QueriesSatisfy IsLowerable (((OTReal.protocol sid encS keyS k C).handle q).run s) := by
  by_cases h : C = {1}
  · subst C
    revert s
    rw [OTReal.receiver_machine]
    intro s
    rcases q with ⟨i,x⟩ | q
    · exact .pure _
    · simpa only [ReceiverReal.protocol, StateT.run, ite_true] using
        program_lowerable sid (ReceiverReal.schedule (Classical.choice ‹Nonempty P.Table›) q s)
  · revert s
    let motive (M : QMachine (ReceiverReal.Reg P Sid) (ReceiverReal.SetupL P Sid k)
      Programmable.PublicSpec (Sum.elim (ReceiverReal.PL P k) (ReceiverReal.NL P k))
      (protocolSpec 2 (BatchInput P) (OTOutput P.Output) (ReceiverRuntime.Schedule P) (Option (FS.Message P)))) := ∀ s : M.State, QueriesSatisfy IsLowerable ((M.handle q).run s)
    change motive (OTReal.protocol sid encS keyS k C)
    unfold OTReal.protocol
    rw [ite_eq_right h]
    intro s
    rcases q with ⟨i,x⟩ | q
    · exact .pure _
    · exact program_lowerable sid _

omit [DecidableEq Sid] in
theorem authenticated_lowerable (sid : Sid) (encS : ProbComp P.EncCoins) (keyS : ProbComp P.KeyCoins)
    (k : ℕ) (C : Finset (Fin 2)) (q) (s : (AuthenticatedReal.protocol sid encS keyS k C).State) :
    QueriesSatisfy IsLowerable (((AuthenticatedReal.protocol sid encS keyS k C).handle q).run s) := by
  unfold AuthenticatedReal.protocol
  apply satisfies_simulate (fun _ => trivial) _ _ (raw_lowerable sid encS keyS k C q s)
  rintro (op | ⟨_ | _,e⟩) hop
  · rcases op with ⟨n,e,a⟩
    cases a <;> exact .query hop
  · exact .query trivial

def protocol (sid : Sid) (encS : ProbComp P.EncCoins) (keyS : ProbComp P.KeyCoins) :=
  fun k C => CertifiedSimLowerController.machine (AuthenticatedReal.protocol sid encS keyS k C)

omit [DecidableEq Sid] in
theorem elementary (sid : Sid) (encS : ProbComp P.EncCoins) (keyS : ProbComp P.KeyCoins)
    (k : ℕ) (C : Finset (Fin 2)) (q) (s : (protocol sid encS keyS k C).State) :
    QueriesSatisfy IsElementaryReq (((protocol sid encS keyS k C).handle q).run s) :=
  CertifiedSimLowerController.machine_elementary _ (authenticated_lowerable sid encS keyS k C) q s

end QromOT.BatchOT.Global.CertifiedRealElementary
