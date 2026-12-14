module

public import EchoOT.InteractiveSender
public import EchoOT.NativePreludeCut
public import EchoOT.NativeSenderIdealWindowReplay
import all EchoOT.InteractiveSender
import all EchoOT.NativeSenderIdealCursor
import all EchoOT.NativeSenderIdealReplay
import all EchoOT.NativeSenderReceiptNative
import all EchoOT.Execution
import all EchoOT.LocalUC

/-! After the private launch, actual ideal ports match the extracted receiver through termination. -/

public section
namespace EchoOT.InteractiveSender

open LocalUC PackedInstance NativeReplay HonestSimulation NativeSenderIdealReplay NativeVirtualPrelude NativeVirtualCoupling
open scoped Classical
attribute [local instance] Parameters.prime

variable (p : Parameters) {Q V Proof PC SC Pad : ℕ → Type}
  [∀ j, DecidableEq (Q j)] [∀ j, Fintype (V j)] [∀ j, Nonempty (V j)]
  (B : Backend p Q V Proof PC SC) (D : ProofDomains.Family p.Keys Q V Pad)
  (ports : Ports p B D) (i : ℕ) (A : p.Matrix i)
  (tape : SenderMachine.Tape (primitives p B i A))

local notation "I" => instanceAt p B D ports
local notation "Pr" => primitives p B i A
local notation "M" => roleEndpoint p B D ports i A tape
local notation "X" => State p B i A

set_option backward.isDefEq.respectTransparency false in
theorem environment_table_independent (H G : D.oracle.Table i) (s : Cursor D.oracle i X) (a : EnvAction) :
    envStep (M H) s a = envStep (M G) s a := by
  cases a with
  | output | send | invalid => rfl
  | party j w =>
    change Progress.resume (routeWord (M H) {s with envLeft := s.envLeft-1} (.honestParty j) w) =
      Progress.resume (routeWord (M G) {s with envLeft := s.envLeft-1} (.honestParty j) w)
    unfold routeWord
    cases h : ((M H).partyInput).decode w with
    | none =>
      have h' : ((M G).partyInput).decode w = none := h
      simp only [h']
    | some a =>
      have h' : ((M G).partyInput).decode w = some a := h
      simp only [h']
      fin_cases j
      · rfl
      · cases exactStep : Ideal.inputStep 1 (a : Ideal.Input (Pr).Message) s.endpoint.2 with
        | mk reply next =>
          cases reply <;> simp [call,roleEndpoint,withRoute,roleRoute,Execution.route,encodeReply,
            show (1 : Fin 2) ≠ 0 from by decide,exactStep]

variable (G : D.oracle.Table i) (b : Bool)

def Warm (s : Cursor D.oracle i X) : Prop :=
  s.table = G ∧ ∃ shadow : NativeSenderReceipt.St Pr, Related Pr tape b shadow s.endpoint

private theorem warm_ready (s : Cursor D.oracle i X) (h : Warm p B D i A tape G b s) :
    prepared (synchronize p B D i A tape) s = s := by
  obtain ⟨_,shadow,rel⟩ := h
  have phase : s.endpoint.1.phase ≠ .waiting := by
    rw [rel.network]
    cases phase : shadow.phase <;> simp [shadowState,phase]
  unfold prepared
  rw [synchronize_ready p B D i A tape s (.inl phase)]

private theorem warm_route (s : Cursor D.oracle i X) (h : Warm p B D i A tape G b s)
    (q : Execution.Command (M G).In (M G).NetQ) :
    Warm p B D i A tape G b {s with endpoint := ((M G).route s.endpoint q).2} := by
  obtain ⟨table,shadow,rel⟩ := h
  exact ⟨table,_,(route_related Pr tape (B.proofSystem i A) (D.tables i G) b shadow s.endpoint rel q).2⟩

private theorem warm_env (s : Cursor D.oracle i X) (a : EnvAction) (t : Cursor D.oracle i X)
    (h : Warm p B D i A tape G b s) (move : envStep (M G) s a = .resume t) :
    Warm p B D i A tape G b t := by
  cases a with
  | output => contradiction
  | invalid | send => cases move; exact h
  | party j w =>
    cases move
    unfold routeWord
    split
    · exact h
    · rename_i cmd _
      have keep := warm_route p B D ports i A tape G b s h (.honestParty j cmd)
      exact keep

private theorem warm_side (s : Cursor D.oracle i X) (a : SideAction) (h : Warm p B D i A tape G b s) :
    Warm p B D i A tape G b (sideStep (M G) s a) := by
  cases a with
  | send | halt | invalid | program => exact h
  | party j w =>
    simp only [sideStep,routeWord]
    cases read : ((M G).partyInput).decode w with
    | none => exact h
    | some cmd => exact warm_route p B D ports i A tape G b s h (.corruptParty j cmd)
  | schedule w =>
    simp only [sideStep]
    cases read : ((M G).networkQuery).decode w with
    | none => exact h
    | some q => exact warm_route p B D ports i A tape G b s h (.network q)

variable (Z Adv : Controller D.oracle) {R : Type} [Fintype R]

/-- Full warm suffix equality, starting with any related pair of private
states and continuing with the same two native scheduled actors. -/
theorem after_launch_accept (H : D.oracle.Table i) (s : Cursor D.oracle i (Coupled Pr tape b))
    (atTable : s.table = G) (v : World Z Adv (R := R) i) :
    NativeVirtualPrelude.accept Z Adv (M H) (InteractiveSender.side p B D ports i A tape) (synchronize p B D i A tape)
        ((I).publicWord i {0} A) (cursorMap Coupled.role s) v =
      LocalUC.accept Z Adv (extractedEndpoint p B D ports i A tape G b) ((I).publicWord i {0} A)
        (cursorMap Coupled.shadow s) v := by
  rw [role_accept p B D ports i A tape G b Z Adv s v]
  apply NativeVirtualPrelude.agrees_after Z Adv (M H) _ _ _ (M G) (Warm p B D i A tape G b)
  · exact fun t a _ => environment_table_independent p B D ports i A tape H G t a
  · exact warm_env p B D ports i A tape G b
  · exact fun _ h => h
  · exact warm_ready p B D i A tape G b
  · intro u a rel
    change sideStep (M u.table) u a = _
    rw [rel.1]
  · exact warm_side p B D ports i A tape G b
  · exact ⟨atTable,s.endpoint.shadow,s.endpoint.related⟩

end EchoOT.InteractiveSender
