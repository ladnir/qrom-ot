import QromOT.Grouped.HostIdeal

/-! # Endpoint semantics without the zero scratch register

This is a normal form for analyzing the two live machines. The public
evaluation still acts coherently on the caller's donated wires. The
programming operation still uses the stamped identity and the same global
resource state, including writes outside the reserved namespace.
-/

noncomputable section
namespace QromOT.BatchOT.Grouped.Shape.Encoding

open Cslib Cslib.Quantum Cslib.Crypto.Protocols.UC Cslib.Crypto.Protocols.UC.Quantum
open Cslib.Crypto.Protocols.UC.GlobalPort (Stamped)
open Cslib.Crypto.Protocols.UC.ProgrammableRO (Position)
open Cslib.Crypto.Protocols.UC.Quantum.ProgrammableRO (State)
open QromOT.BatchOTq QromOT.BatchOT.Global
set_option synthInstance.maxSize 2400
set_option maxHeartbeats 1200000

variable {P : Params} {S : Shape P} {Sid W Ref α : Type} (E : S.Encoding Sid)

abbrev CL (S : Shape P) := Sum.elim (LP P) (Sim.Lend S 0)
abbrev CR (S : Shape P) := execSpec 2 (BatchInput P) (OTOutput P.Output) (Sim.Control S) (Sim.Return S)
abbrev XL := Sum.elim (CL S) (Stamped (Position Sid 2) (E.setupL 0))
abbrev XR (S : Shape P) (Sid : Type) := CR S ⊕ₒ Stamped (Position Sid 2) (setupR S)
abbrev Endpoint := QMachine E.RealW (fun _ : Empty => Empty) OracleSpec.empty E.XL (XR S Sid)
abbrev CallerProgram (W α : Type) := ProbOracleComp (QPorts W E.XL (XR S Sid)) α
abbrev Device (W Ref : Type) [Wires W] [Fintype Ref] := DeviceState (Wires.card W) Ref Unit

structure Model (S : Shape P) (Sid X : Type) where
  classical : (i : _) → X → PMF (CR S i × X)
  oracle : X → State Sid S.Value
  update : X → State Sid S.Value → X

variable [Wires W] [Fintype Ref] [DecidableEq Ref] [DecidableEq Sid] {X : Type}
  (D : Model S Sid X)

def kernel (W Ref : Type) [Wires W] [Fintype Ref] [DecidableEq Ref] :
    (q : _) → StateT (X × Device W Ref) PMF (QPorts W E.XL (XR S Sid) q)
  | .inl op => fun (s,ρ) =>
      (closedHandler W (.inl op) ρ).map fun y => (y.1,s,y.2)
  | .inr ⟨.inl i,_⟩ => fun (s,ρ) =>
      (D.classical i s).map fun y => (y.1,y.2,ρ)
  | .inr ⟨.inr (_, .eval),e⟩ => fun (s,ρ) =>
      (closedHandler W (.inl ⟨E.Width,e,.unitary
        (xorGate ((D.oracle s).answer E.answer E.address.dec))⟩) ρ).map fun y => (y.1,s,y.2)
  | .inr ⟨.inr (c, .program ws),_⟩ => fun (s,ρ) =>
      let b := (D.oracle s).program c ws
      PMF.pure (b.1,D.update s b.2,ρ)

def play (μ : PMF X) (Y : E.CallerProgram W α) (ρ : Device W Ref) : PMF α :=
  μ.bind fun s => (ProbOracleComp.runWith (E.kernel D W Ref) Y (s,ρ)).map Prod.fst

variable (B : E.Endpoint) (F : Model S Sid B.State)

def pad (E : S.Encoding Sid) {X W Ref : Type} [Wires W] [Fintype Ref] [DecidableEq Ref]
    (x : X × Device W Ref) : X × Device (W ⊕ E.RealW) Ref :=
  (x.1,zeroExtend x.2 E.Width)

theorem play_eq (Y : E.CallerProgram W α) (ρ : Device W Ref)
    (h : ∀ q s, (E.kernel F W Ref q s).map (fun y => (y.1,E.pad y.2)) =
      B.closedCall W Ref q (E.pad s)) :
    B.run Y ρ = E.play F B.init.eval Y ρ := by
  rw [QMachine.run_eq_closedCall]
  apply congrArg (PMF.bind _)
  funext s
  have e := ProbOracleComp.runWith_map_state (E.kernel F W Ref)
    (B.closedCall W Ref) E.pad h Y (s,ρ)
  refine (congrArg (PMF.map Prod.fst) e.symm).trans ?_
  rw [PMF.map_comp]
  rfl

end QromOT.BatchOT.Grouped.Shape.Encoding
