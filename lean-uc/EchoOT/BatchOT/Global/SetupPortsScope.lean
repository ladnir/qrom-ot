import EchoOT.BatchOT.Global.SetupPorts

/-! # Scope the setup controls of a protocol

The protocol writes in a local command type. The execution installs the command
map, while preserving public setup calls and their lent wires. -/

namespace Cslib.Crypto.Protocols.UC.Quantum.SetupPorts
open Cslib Cslib.Quantum

section Imports

variable {Public LocalControl Control V : Type}
  {PublicL : Public → Type} {ControlL : Control → Type}
  {PublicSpec : Public → Type} {ControlSpec : Control → Type}

local notation "Full" => QPorts V (Sum.elim PublicL ControlL) (PublicSpec ⊕ₒ ControlSpec)

/-- Translate only the local control branch. Public and device calls retain
the same wire embedding. -/
def scopeImports (mapControl : LocalControl → Control) :
    (q : QOp V ⊕ (Σ g, Sum.elim PublicL (fun cmd => ControlL (mapControl cmd)) g ↪ V)) →
      ProbOracleComp Full
        (QPorts V (Sum.elim PublicL (fun cmd => ControlL (mapControl cmd)))
          (PublicSpec ⊕ₒ fun cmd => ControlSpec (mapControl cmd)) q)
  | .inl op => ProbOracleComp.query (spec := Full) (.inl op)
  | .inr ⟨.inl g,e⟩ => ProbOracleComp.query (spec := Full) (.inr ⟨.inl g,e⟩)
  | .inr ⟨.inr g,e⟩ => ProbOracleComp.query (spec := Full) (.inr ⟨.inr (mapControl g),e⟩)

@[simp] theorem scopeImports_device (mapControl : LocalControl → Control) (op : QOp V) :
    scopeImports (PublicL := PublicL) (ControlL := ControlL) (PublicSpec := PublicSpec)
        (ControlSpec := ControlSpec) mapControl (.inl op) =
      ProbOracleComp.query (spec := Full) (.inl op) := rfl

@[simp] theorem scopeImports_public (mapControl : LocalControl → Control) (g : Public) (e : PublicL g ↪ V) :
    scopeImports (ControlL := ControlL) (PublicSpec := PublicSpec) (ControlSpec := ControlSpec)
        mapControl (.inr ⟨.inl g,e⟩) =
      ProbOracleComp.query (spec := Full) (.inr ⟨.inl g,e⟩) := rfl

@[simp] theorem scopeImports_control (mapControl : LocalControl → Control) (g : LocalControl)
    (e : ControlL (mapControl g) ↪ V) :
    scopeImports (PublicL := PublicL) (PublicSpec := PublicSpec) (ControlSpec := ControlSpec)
        mapControl (.inr ⟨.inr g,e⟩) =
      ProbOracleComp.query (spec := Full) (.inr ⟨.inr (mapControl g),e⟩) := rfl

/-- Charge each setup control outside the installed command map's image. -/
noncomputable def outsideControlCost (mapControl : LocalControl → Control) :
    ℕ ⊕ (QOp V ⊕ (Σ g, Sum.elim PublicL ControlL g ↪ V)) → ℕ := by
  classical
  exact fun
    | .inr (.inr ⟨.inr g,_⟩) => if g ∈ Set.range mapControl then 0 else 1
    | _ => 0

theorem scopeImports_bounded (mapControl : LocalControl → Control)
    (q : QOp V ⊕ (Σ g, Sum.elim PublicL (fun cmd => ControlL (mapControl cmd)) g ↪ V)) :
    OracleComp.IsQueryBounded
      (scopeImports (PublicSpec := PublicSpec) (ControlSpec := ControlSpec) mapControl q) 1 := by
  rcases q with op | ⟨g,e⟩
  · exact OracleComp.IsCostBounded.query _
  · cases g <;> exact OracleComp.IsCostBounded.query _

/-- Every path makes zero out-of-scope control calls, regardless of how many
other queries and samples the source program makes. -/
theorem scopeImports_zero_outside (mapControl : LocalControl → Control) {α : Type}
    (p : ProbOracleComp (QPorts V (Sum.elim PublicL (fun cmd => ControlL (mapControl cmd)))
      (PublicSpec ⊕ₒ fun cmd => ControlSpec (mapControl cmd))) α) :
    OracleComp.IsCostBounded (outsideControlCost mapControl)
      (ProbOracleComp.simulate (scopeImports mapControl) p) 0 := by
  rw [ProbOracleComp.simulate, OracleComp.substitute_eq_interpret]
  apply OracleComp.IsCostBounded.interpret (cost := fun _ => 0)
  · rintro (k | op | ⟨g,e⟩)
    · exact OracleComp.IsCostBounded.query _
    · exact OracleComp.IsCostBounded.query _
    · cases g with
      | inl g => exact OracleComp.IsCostBounded.query _
      | inr g =>
        have h : outsideControlCost (PublicL := PublicL) mapControl
            (.inr (.inr ⟨.inr (mapControl g),e⟩)) = 0 := by
          simp [outsideControlCost]
        exact h ▸ OracleComp.IsCostBounded.query _
  · exact OracleComp.IsCostBounded.of_forall_cost_eq_zero (fun _ => rfl) p

end Imports

variable {n : ℕ} {In Out NetQ NetR Public LocalControl Control : Type}
  {LP : ℕ → Fin n × In → Type} {LN : ℕ → NetQ → Type} {O : ℕ → Type}
  {PublicL : ℕ → Public → Type} {ControlL : ℕ → Control → Type}
  {PublicSpec : Public → Type} {ControlSpec : Control → Type}

/-- Install a local-control protocol in the full shared setup interface. The
local controls can be confined to one fixed principal by the command map. -/
def scopeProtocol (mapControl : LocalControl → Control)
    (π : QGlobalProtocol n In Out NetQ NetR
      (FullL PublicL (fun κ cmd => ControlL κ (mapControl cmd)))
      (PublicSpec ⊕ₒ fun cmd => ControlSpec (mapControl cmd)) O LP LN) :
    QGlobalProtocol n In Out NetQ NetR (FullL PublicL ControlL)
      (PublicSpec ⊕ₒ ControlSpec) O LP LN :=
  fun κ C => {
    State := (π κ C).State
    init := (π κ C).init
    handle := fun q s => ProbOracleComp.simulate (scopeImports mapControl) (((π κ C).handle q).run s) }

theorem scopeProtocol_handle (mapControl : LocalControl → Control)
    (π : QGlobalProtocol n In Out NetQ NetR
      (FullL PublicL (fun κ cmd => ControlL κ (mapControl cmd)))
      (PublicSpec ⊕ₒ fun cmd => ControlSpec (mapControl cmd)) O LP LN)
    (κ : ℕ) (C : Finset (Fin n)) (q : (Fin n × In) ⊕ NetQ) (s : (π κ C).State) :
    ((((scopeProtocol mapControl π) κ C).handle q).run s) =
      ProbOracleComp.simulate (scopeImports mapControl) (((π κ C).handle q).run s) := rfl

theorem scopeProtocol_zero_outside (mapControl : LocalControl → Control)
    (π : QGlobalProtocol n In Out NetQ NetR
      (FullL PublicL (fun κ cmd => ControlL κ (mapControl cmd)))
      (PublicSpec ⊕ₒ fun cmd => ControlSpec (mapControl cmd)) O LP LN)
    (κ : ℕ) (C : Finset (Fin n)) (q : (Fin n × In) ⊕ NetQ) (s : (π κ C).State) :
    OracleComp.IsCostBounded (outsideControlCost mapControl)
      (((((scopeProtocol mapControl π) κ C).handle q).run s)) 0 :=
  scopeImports_zero_outside mapControl _

theorem scopeProtocol_polyBounded (mapControl : LocalControl → Control) {p : Polynomial ℕ}
    {π : QGlobalProtocol n In Out NetQ NetR
      (FullL PublicL (fun κ cmd => ControlL κ (mapControl cmd)))
      (PublicSpec ⊕ₒ fun cmd => ControlSpec (mapControl cmd)) O LP LN}
    (bound : ∀ κ C, (π κ C).IsBounded (p.eval κ)) :
    ∀ κ C, ((scopeProtocol mapControl π) κ C).IsBounded (p.eval κ) := by
  intro κ C
  refine ⟨(bound κ C).1, fun q s => ?_⟩
  exact ProbOracleComp.isQueryBounded_simulate_withSamples (scopeImports_bounded mapControl) ((bound κ C).2 q s)

end Cslib.Crypto.Protocols.UC.Quantum.SetupPorts
