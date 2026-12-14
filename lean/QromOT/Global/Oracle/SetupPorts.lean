import CslibFrontier.Crypto.Protocols.UC.Quantum.GlobalSetup

/-! # Public views of a quantum setup with scoped control

The protocol imports the entire setup interface. The environment and the real
adversary import only its public branch. They lend the same caller wires as in
an ordinary global execution. -/

namespace Cslib.Crypto.Protocols.UC.Quantum.SetupPorts
open Cslib Cslib.Quantum

section Include

variable {Other Public Control V : Type}
  {OtherL : Other → Type} {PublicL : Public → Type} {ControlL : Control → Type}
  {OtherSpec : Other → Type} {PublicSpec : Public → Type} {ControlSpec : Control → Type}

local notation "Full" => QPorts V (Sum.elim OtherL (Sum.elim PublicL ControlL))
  (OtherSpec ⊕ₒ (PublicSpec ⊕ₒ ControlSpec))

/-- Include the public client in the full interface. Every operation is forwarded
once. Only the public setup branch receives an additional tag. -/
def includePublic :
    (q : QOp V ⊕ (Σ g : Other ⊕ Public, Sum.elim OtherL PublicL g ↪ V)) →
      ProbOracleComp Full
        (QPorts V (Sum.elim OtherL PublicL) (OtherSpec ⊕ₒ PublicSpec) q)
  | .inl op => ProbOracleComp.query (spec := Full) (.inl op)
  | .inr ⟨.inl g,e⟩ => ProbOracleComp.query (spec := Full) (.inr ⟨.inl g,e⟩)
  | .inr ⟨.inr g,e⟩ => ProbOracleComp.query (spec := Full) (.inr ⟨.inr (.inl g),e⟩)

@[simp] theorem includePublic_device (op : QOp V) :
    includePublic (OtherL := OtherL) (PublicL := PublicL) (ControlL := ControlL)
        (OtherSpec := OtherSpec) (PublicSpec := PublicSpec) (ControlSpec := ControlSpec) (.inl op) =
      ProbOracleComp.query (spec := Full) (.inl op) := rfl

@[simp] theorem includePublic_other (g : Other) (e : OtherL g ↪ V) :
    includePublic (PublicL := PublicL) (ControlL := ControlL)
        (OtherSpec := OtherSpec) (PublicSpec := PublicSpec) (ControlSpec := ControlSpec) (.inr ⟨.inl g,e⟩) =
      ProbOracleComp.query (spec := Full) (.inr ⟨.inl g,e⟩) := rfl

@[simp] theorem includePublic_setup (g : Public) (e : PublicL g ↪ V) :
    includePublic (OtherL := OtherL) (ControlL := ControlL)
        (OtherSpec := OtherSpec) (PublicSpec := PublicSpec) (ControlSpec := ControlSpec) (.inr ⟨.inr g,e⟩) =
      ProbOracleComp.query (spec := Full) (.inr ⟨.inr (.inl g),e⟩) := rfl

theorem includePublic_bounded
    (q : QOp V ⊕ (Σ g : Other ⊕ Public, Sum.elim OtherL PublicL g ↪ V)) :
    OracleComp.IsQueryBounded
      (includePublic (OtherSpec := OtherSpec) (PublicSpec := PublicSpec) (ControlSpec := ControlSpec)
        (ControlL := ControlL) q) 1 := by
  rcases q with op | ⟨g,e⟩
  · exact OracleComp.IsCostBounded.query _
  · cases g <;> exact OracleComp.IsCostBounded.query _

/-- Charge only private control requests. -/
def controlCharge :
    QOp V ⊕ (Σ g : Other ⊕ (Public ⊕ Control), Sum.elim OtherL (Sum.elim PublicL ControlL) g ↪ V) → ℕ
  | .inr ⟨.inr (.inr _),_⟩ => 1
  | _ => 0

/-- Every public-client program makes zero direct control requests, including
programs which choose subsequent queries from measurements and earlier replies. -/
theorem public_no_control {α : Type}
    (p : ProbOracleComp (QPorts V (Sum.elim OtherL PublicL) (OtherSpec ⊕ₒ PublicSpec)) α) :
    OracleComp.IsCostBounded (Sum.elim (fun _ => 0) controlCharge)
      (ProbOracleComp.simulate (includePublic (ControlSpec := ControlSpec) (ControlL := ControlL)) p) 0 := by
  apply ProbOracleComp.isCostBounded_simulate (cost := fun _ => 0)
  · rintro (op | ⟨g, e⟩)
    · exact OracleComp.IsCostBounded.query _
    · cases g <;> exact OracleComp.IsCostBounded.query _
  · exact OracleComp.IsCostBounded.of_forall_cost_eq_zero (fun x => by cases x <;> rfl) p

end Include

variable {n : ℕ} {In Out NetQ NetR AdvQ AdvR Public Control : Type}
  {LP : ℕ → Fin n × In → Type} {LN : ℕ → NetQ → Type} {LAdv : ℕ → AdvQ → Type}
  {PublicL : ℕ → Public → Type} {ControlL : ℕ → Control → Type}
  {PublicSpec : Public → Type} {ControlSpec : Control → Type} {O : ℕ → Type}

abbrev FullL (PublicL : ℕ → Public → Type) (ControlL : ℕ → Control → Type) :=
  fun κ => Sum.elim (PublicL κ) (ControlL κ)

/-- An arbitrary real adversary with public setup access. -/
def liftAdversary (A : QGlobalExecAdversary n In Out NetQ NetR AdvQ AdvR PublicL PublicSpec LP LN LAdv) :
    QGlobalExecAdversary n In Out NetQ NetR AdvQ AdvR (FullL PublicL ControlL)
      (PublicSpec ⊕ₒ ControlSpec) LP LN LAdv where
  Reg := A.Reg
  wires := A.wires
  machine κ C :=
    { State := (A κ C).State
      init := (A κ C).init
      handle := fun q s => ProbOracleComp.simulate includePublic (((A κ C).handle q).run s) }

/-- An arbitrary environment with public setup access. Its initial quantum
state and register are preserved. -/
def liftEnvironment (Z : QGlobalEnvironment n In Out AdvQ AdvR PublicL PublicSpec LP LAdv) :
    QGlobalEnvironment n In Out AdvQ AdvR (FullL PublicL ControlL) (PublicSpec ⊕ₒ ControlSpec) LP LAdv where
  Reg := Z.Reg
  wires := Z.wires
  init := Z.init
  prog κ z := ProbOracleComp.simulate includePublic (Z κ z)

theorem liftAdversary_handle
    (A : QGlobalExecAdversary n In Out NetQ NetR AdvQ AdvR PublicL PublicSpec LP LN LAdv)
    (κ : ℕ) (C : Finset (Fin n)) (q : AdvQ) (s : (A κ C).State) :
    (((liftAdversary (ControlL := ControlL) (ControlSpec := ControlSpec) A) κ C).handle q).run s =
      ProbOracleComp.simulate includePublic (((A κ C).handle q).run s) := rfl

theorem liftEnvironment_prog (Z : QGlobalEnvironment n In Out AdvQ AdvR PublicL PublicSpec LP LAdv)
    (κ : ℕ) (z : List Bool) :
    (liftEnvironment (ControlL := ControlL) (ControlSpec := ControlSpec) Z) κ z =
      ProbOracleComp.simulate includePublic (Z κ z) := rfl

theorem liftAdversary_polyBounded {p : Polynomial ℕ}
    {A : QGlobalExecAdversary n In Out NetQ NetR AdvQ AdvR PublicL PublicSpec LP LN LAdv}
    (hA : A.PolyBounded p) :
    (liftAdversary (ControlL := ControlL) (ControlSpec := ControlSpec) A).PolyBounded p := by
  intro κ C
  refine ⟨(hA κ C).1, fun q s => ?_⟩
  exact ProbOracleComp.isQueryBounded_simulate_withSamples includePublic_bounded ((hA κ C).2 q s)

theorem liftEnvironment_polyBounded {p : Polynomial ℕ}
    {Z : QGlobalEnvironment n In Out AdvQ AdvR PublicL PublicSpec LP LAdv}
    (hZ : Z.PolyBounded p) :
    (liftEnvironment (ControlL := ControlL) (ControlSpec := ControlSpec) Z).PolyBounded p := by
  intro κ z
  exact ProbOracleComp.isQueryBounded_simulate_withSamples includePublic_bounded (hZ κ z)

/-- Use the actual global execution with a full setup interface and a public-only
view for the environment and real adversary. -/
noncomputable def exec [∀ κ, Wires (O κ)]
    (G : QGlobalSetup (FullL PublicL ControlL) (PublicSpec ⊕ₒ ControlSpec))
    (π : QGlobalProtocol n In Out NetQ NetR (FullL PublicL ControlL) (PublicSpec ⊕ₒ ControlSpec) O LP LN)
    (A : QGlobalExecAdversary n In Out NetQ NetR AdvQ AdvR PublicL PublicSpec LP LN LAdv)
    (C : Finset (Fin n)) (Z : QGlobalEnvironment n In Out AdvQ AdvR PublicL PublicSpec LP LAdv)
    (κ : ℕ) (z : List Bool) : PMF Bool :=
  qgExec G π (liftAdversary A) C (liftEnvironment Z) κ z

end Cslib.Crypto.Protocols.UC.Quantum.SetupPorts
