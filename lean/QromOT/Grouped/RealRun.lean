import QromOT.Grouped.PublicRun

/-! # The full real experiment in the normal form -/

noncomputable section
namespace QromOT.BatchOT.Grouped.Shape.Encoding

open Cslib Cslib.Quantum Cslib.Crypto.Protocols.UC Cslib.Crypto.Protocols.UC.Quantum
open Cslib.Crypto.Protocols.UC.Quantum.ProgrammableRO (State)
open QromOT.BatchOTq QromOT.BatchOT.Global.AuthenticatedAbsorb
set_option synthInstance.maxSize 2400
set_option maxHeartbeats 1500000

variable {P : Params} {S : Shape P} {Sid W Ref α : Type}
  (E : S.Encoding Sid) (sid : Sid) (C : Finset (Fin 2)) (k : ℕ)

def plainReal (S : Shape P) : Model S Sid (S.Memory × State Sid S.Value) where
  oracle := Prod.snd
  update s g := (s.1,g)
  classical
    | .inl (i,x) => fun (st,g) =>
      let y := party C i x st
      PMF.pure (y.1,y.2,g)
    | .inr (.inl _) => fun s => PMF.pure (.inl none,s)
    | .inr (.inr q) => fun (st,g) =>
      let y := networkAt (localTable sid g) C q st
      PMF.pure (.inr y.1,y.2,g)

variable [Wires W] [Fintype Ref] [DecidableEq Ref] [DecidableEq Sid]

theorem splitC : C = ∅ ∨ C = {0} ∨ C = {1} ∨ C = Finset.univ := by revert C; decide

omit [DecidableEq Sid] in
theorem plain_reply (B : E.Endpoint)
    (i : _) (e : CL S i ↪ W) (s t : B.State) (r : CR S i) (ρ : Device W Ref)
    (h : ((B.handle (.inl i)).run s) = pure (r,t)) :
    B.closedCall W Ref (.inr ⟨.inl i,e⟩) (s,zeroExtend ρ E.Width) =
      (PMF.pure (r,t)).map fun y => (y.1,y.2,zeroExtend ρ E.Width) := by
  erw [QMachine.closedCall_inr,h,ProbOracleComp.simulate_pure,ProbOracleComp.runWith_pure,
    PMF.pure_map,PMF.pure_map]

variable [Fintype Sid] [∀ x, Nonempty (S.Value x)]
  [LocalCodec S.codec] [Nonempty S.codec.Random] [Nonempty P.OutSeed]
  [Nonempty {δ : P.L // P.π δ = 1}] [Nonempty P.Salt] [Nonempty P.Offset] [Nonempty P.OutSalt]
  (enc : ProbComp P.EncCoins) (key : ProbComp P.KeyCoins)

theorem real_run (Y : E.CallerProgram W α) (ρ : Device W Ref) :
    (E.backend sid enc key C k).run Y ρ =
      E.play (plainReal sid C S) (E.backend sid enc key C k).init.eval Y ρ := by
  apply from_classical
  · constructor <;> intros <;> rfl
  rintro (⟨i,x⟩ | ⟨i,x⟩ | q) e ⟨mem,g⟩ d
  · change _ = (PMF.pure _).map _
    apply plain_reply
    rcases splitC C with rfl | rfl | rfl | rfl <;> fin_cases i <;> rfl
  · change _ = (PMF.pure _).map _
    apply plain_reply
    rcases splitC C with rfl | rfl | rfl | rfl <;> fin_cases i <;> rfl
  · change _ = (PMF.pure _).map _
    erw [PMF.pure_map]
    exact closed_schedule E sid g enc key C k q mem e d

end QromOT.BatchOT.Grouped.Shape.Encoding
