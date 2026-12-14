import EchoOT.BatchOT.Global.OTEndpoint
import EchoOT.BatchOT.Global.ReceiverUC
import EchoOT.BatchOT.Global.OTReal

/-! # The receiver simulator on the common global OT endpoint -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
namespace EchoOT.BatchOT.Global.OTReceiverTransport
open Cslib Cslib.Quantum Cslib.Crypto.Protocols.UC Cslib.Crypto.Protocols.UC.Quantum
open EchoOT.BatchOTq GlobalLayout Programmable ReceiverReal
open OTEndpoint (receiverBack)

variable {P : Params} {Sid AQ AR V : Type} [Session Sid] {LA : ℕ → AQ → Type}
abbrev IAdv (P : Params) (Sid AQ AR : Type) [Session Sid] (LA : ℕ → AQ → Type) :=
  QGlobalExecAdversary 2 (BatchInput P) (OTOutput P.Output) (OTEndpoint.Back P) OTEndpoint.Reply
    AQ AR (SetupL P Sid) PublicSpec (PL P) (ReceiverWrite.ClassicalL (OTEndpoint.Back P)) LA

abbrev RL (P : Params) (B : Type) := Sum.elim (LP P) (fun _ : B => Empty)
abbrev Net (P : Params) (B : Type) :=
  netSpec (RoutedNetQ 2 (BatchInput P) B) (RoutedNetR (OTOutput P.Output) OTEndpoint.Reply)
variable {G : Type} {LG : G → Type} {GS : G → Type}

private def changeCall : (q : QOp V ⊕ (Σ i, Sum.elim (RL P (ReceiverWrite.Back P)) LG i ↪ V)) →
    ProbOracleComp (QPorts V (Sum.elim (RL P (OTEndpoint.Back P)) LG) (Net P (OTEndpoint.Back P) ⊕ₒ GS))
      (QPorts V (Sum.elim (RL P (ReceiverWrite.Back P)) LG) (Net P (ReceiverWrite.Back P) ⊕ₒ GS) q)
  | .inl op => ProbOracleComp.query (spec := QPorts V (Sum.elim (RL P (OTEndpoint.Back P)) LG) (Net P (OTEndpoint.Back P) ⊕ₒ GS)) (.inl op)
  | .inr ⟨.inl (.inl p),e⟩ => ProbOracleComp.query (spec := QPorts V (Sum.elim (RL P (OTEndpoint.Back P)) LG) (Net P (OTEndpoint.Back P) ⊕ₒ GS)) (.inr ⟨.inl (.inl p),e⟩)
  | .inr ⟨.inl (.inr b),e⟩ => ProbOracleComp.query (spec := QPorts V (Sum.elim (RL P (OTEndpoint.Back P)) LG) (Net P (OTEndpoint.Back P) ⊕ₒ GS)) (.inr ⟨.inl (.inr (receiverBack b)),e⟩)
  | .inr ⟨.inr g,e⟩ => ProbOracleComp.query (spec := QPorts V (Sum.elim (RL P (OTEndpoint.Back P)) LG) (Net P (OTEndpoint.Back P) ⊕ₒ GS)) (.inr ⟨.inr g,e⟩)

def adapt (S : ReceiverDummyIdeal.IdealAdv (P := P) (Sid := Sid) (LA := LA) (AR := AR)) :
    IAdv P Sid AQ AR LA where
  Reg := S.Reg
  wires := S.wires
  machine κ C := {
    State := (S κ C).State
    init := (S κ C).init
    handle q s := ProbOracleComp.simulate changeCall (((S κ C).handle q).run s) }

private abbrev FL (P : Params) (B : Type) (LG : G → Type) := Sum.elim (Sum.elim (LP P) (RL P B)) LG
private abbrev FP (P : Params) (B : Type) (GS : G → Type) :=
  protocolSpec 2 (BatchInput P) (OTOutput P.Output) (RoutedNetQ 2 (BatchInput P) B)
    (RoutedNetR (OTOutput P.Output) OTEndpoint.Reply) ⊕ₒ GS

private def fullCall : (q : QOp V ⊕ (Σ i, FL P (ReceiverWrite.Back P) LG i ↪ V)) →
    ProbOracleComp (QPorts V (FL P (OTEndpoint.Back P) LG) (FP P (OTEndpoint.Back P) GS))
      (QPorts V (FL P (ReceiverWrite.Back P) LG) (FP P (ReceiverWrite.Back P) GS) q)
  | .inl op => ProbOracleComp.query (spec := QPorts V (FL P (OTEndpoint.Back P) LG) (FP P (OTEndpoint.Back P) GS)) (.inl op)
  | .inr ⟨.inl (.inl p),e⟩ => ProbOracleComp.query (spec := QPorts V (FL P (OTEndpoint.Back P) LG) (FP P (OTEndpoint.Back P) GS)) (.inr ⟨.inl (.inl p),e⟩)
  | .inr ⟨.inl (.inr (.inl p)),e⟩ => ProbOracleComp.query (spec := QPorts V (FL P (OTEndpoint.Back P) LG) (FP P (OTEndpoint.Back P) GS)) (.inr ⟨.inl (.inr (.inl p)),e⟩)
  | .inr ⟨.inl (.inr (.inr b)),e⟩ => ProbOracleComp.query (spec := QPorts V (FL P (OTEndpoint.Back P) LG) (FP P (OTEndpoint.Back P) GS)) (.inr ⟨.inl (.inr (.inr (receiverBack b))),e⟩)
  | .inr ⟨.inr g,e⟩ => ProbOracleComp.query (spec := QPorts V (FL P (OTEndpoint.Back P) LG) (FP P (OTEndpoint.Back P) GS)) (.inr ⟨.inr g,e⟩)

private abbrev BigL (P : Params) (Sid : Type) [Session Sid] :=
  Sum.elim (SetupL P Sid 0) (ControlLend P Sid)
private abbrev big (S : IAdv P Sid AQ AR LA) (κ : ℕ) (C : Finset (Fin 2)) :=
  ((SetupPorts.liftAdversary (ControlSpec := ControlSpec P Sid) (ControlL := fun _ => ControlLend P Sid) S)
    κ C).gLiftAdversary (LP := LP P) (Out := OTOutput P.Output)
private abbrev small (S : ReceiverDummyIdeal.IdealAdv (P := P) (Sid := Sid) (LA := LA) (AR := AR))
    (κ : ℕ) (C : Finset (Fin 2)) :=
  ((SetupPorts.liftAdversary (ControlSpec := ControlSpec P Sid) (ControlL := fun _ => ControlLend P Sid) S)
    κ C).gLiftAdversary (LP := LP P) (Out := OTOutput P.Output)

private theorem big_handle (S : ReceiverDummyIdeal.IdealAdv (P := P) (Sid := Sid) (LA := LA) (AR := AR))
    (κ : ℕ) (C : Finset (Fin 2)) (q) (s : (S κ C).State) :
    (((big (adapt S) κ C).handle q).run s) =
      ProbOracleComp.simulate fullCall (((small S κ C).handle q).run s) := by
  rcases q with (p|a)|g
  · erw [QMachine.gLiftAdversary_handle_party,QMachine.gLiftAdversary_handle_party,
      ProbOracleComp.simulate_map,ProbOracleComp.simulate_query]
    rfl
  · erw [QMachine.gLiftAdversary_handle_adv,QMachine.gLiftAdversary_handle_adv,
      SetupPorts.liftAdversary_handle,SetupPorts.liftAdversary_handle]
    simp only [adapt,StateT.run,ProbOracleComp.simulate_simulate]
    apply congrArg (fun f => ProbOracleComp.simulate f (((S κ C).handle a).run s))
    funext i
    rcases i with op|⟨(p|b)|g,e⟩ <;>
      simp only [changeCall,fullCall,SetupPorts.includePublic,liftNetImportsWithG,ProbOracleComp.simulate_query]
  · erw [QMachine.gLiftAdversary_handle_setup,QMachine.gLiftAdversary_handle_setup,
      ProbOracleComp.simulate_map,ProbOracleComp.simulate_query]
    rfl

private abbrev smallEnd (a b : ℕ) (sid : Sid) (κ : ℕ) (C : Finset (Fin 2)) :=
  (((ReceiverWrite.endpoint (P := P) a b sid κ C).routeCorrupt C).shareRight)
private abbrev bigEnd (a b : ℕ) (sid : Sid) (κ : ℕ) (C : Finset (Fin 2)) :=
  (((OTEndpoint.endpoint (P := P) a b sid κ C).routeCorrupt C).shareRight)

omit [Session Sid] in
private theorem interface_run {O X : Type} (a b : ℕ) (sid : Sid) (κ : ℕ) (C : Finset (Fin 2))
    (f : (O ⊕ Empty) ⊕ X ↪ V)
    (Y : ProbOracleComp (QPorts (O ⊕ X) (FL P (ReceiverWrite.Back P)
      (Lend P Sid a b)) (FP P (ReceiverWrite.Back P) (Spec P Sid))) α) (s : BatchState P) :
    ((bigEnd a b sid κ C).below O f).runFrom (ProbOracleComp.simulate fullCall Y) s =
      ((smallEnd a b sid κ C).below O f).runFrom Y s := by
  induction Y using ProbOracleComp.induction generalizing s with
  | pure _ => rfl
  | sample_bind _ k ih =>
    simp only [ProbOracleComp.simulate_bind,ProbOracleComp.simulate_sample,Machine.runFrom_bind,Machine.runFrom_sample,ih]
    rfl
  | query_bind q k ih =>
    erw [ProbOracleComp.simulate_bind,ProbOracleComp.simulate_query,Machine.runFrom_bind,Machine.runFrom_bind,
      Machine.runFrom_query]
    have eq : ((bigEnd a b sid κ C).below O f).runFrom (fullCall q) s =
        (((smallEnd a b sid κ C).below O f).handle q).run s := by
      rcases q with op | ⟨(p | (p | v)) | g,e⟩
      · exact Machine.runFrom_query _ _ _
      · erw [Machine.runFrom_query]
        rfl
      · erw [Machine.runFrom_query]
        rfl
      · erw [Machine.runFrom_query,QMachine.below_handle_inr,QMachine.below_handle_inr,
          QMachine.shareRight_handle_inl,QMachine.shareRight_handle_inl,
          QMachine.routeCorrupt_handle_inr_inr,QMachine.routeCorrupt_handle_inr_inr,
          StateT.run_map,StateT.run_map,OTEndpoint.receiver_back]
        rfl
      · exact Machine.runFrom_query _ _ _
    rw [eq]
    exact bind_congr fun x => ih x.1 x.2

theorem paired (sid : Sid) (S : ReceiverDummyIdeal.IdealAdv (P := P) (Sid := Sid) (LA := LA) (AR := AR))
    (κ : ℕ) (C : Finset (Fin 2)) :
    (big (adapt S) κ C).comp (bigEnd (addressBits P Sid) (answerBits P) sid κ C) =
      (small S κ C).comp (smallEnd (addressBits P Sid) (answerBits P) sid κ C) := by
  let a := addressBits P Sid
  let b := answerBits P
  have eq : ∀ q (st : (S κ C).State × BatchState P),
      ((((big (adapt S) κ C).comp (bigEnd a b sid κ C)).handle q).run st) =
      ((((small S κ C).comp (smallEnd a b sid κ C)).handle q).run st) := by
    intro q st
    erw [QMachine.comp_handle_run_below,QMachine.comp_handle_run_below,big_handle,interface_run]
    rfl
  exact congrArg (QMachine.mk ((S κ C).State × BatchState P) _) (funext fun q => funext (eq q))

variable [DecidableEq Sid] [Nonempty P.Table] [Nonempty P.Seed]
/-- Including the receiver simulator in the common endpoint preserves the law
of each stock global execution for every public environment and schedule. -/
theorem execution_eq (sid : Sid) (S : ReceiverDummyIdeal.IdealAdv (P := P) (Sid := Sid) (LA := LA) (AR := AR))
    (C : Finset (Fin 2)) (Z : ReceiverDummy.Env P Sid AQ AR LA) (κ : ℕ) (z : List Bool) :
    SetupPorts.exec (canonicalSetup P Sid) (OTEndpoint.endpoint (addressBits P Sid) (answerBits P) sid)
        (adapt S) C Z κ z =
      SetupPorts.exec (canonicalSetup P Sid) (ReceiverWrite.endpoint (addressBits P Sid) (answerBits P) sid)
        S C Z κ z := by
  unfold SetupPorts.exec qgExec qgExecMachine
  rw [paired sid S κ C]
  rfl

end EchoOT.BatchOT.Global.OTReceiverTransport
