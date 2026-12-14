import EchoOT.BatchOT.Global.AuthenticatedDistance

/-! # An independent binding function for the prefix hybrid -/

noncomputable section
namespace EchoOT.BatchOT.Global.AuthenticatedShadow

open Cslib Cslib.Quantum Cslib.Crypto.Protocols.UC Cslib.Crypto.Protocols.UC.Quantum
open EchoOT.BatchOTq

variable {P : Params} {Sid O I : Type} {LI Rep : I → Type} [Session Sid] [DecidableEq Sid]
variable (M : Core P Sid O I LI Rep) [Wires O] [Nonempty P.Salt]
variable {Ξ W Ref α : Type} [Wires W] [Fintype Ref] [DecidableEq Ref]

/-- Draw the auxiliary binding function independently of the initial setup,
the protocol coins and the salt. Only the hidden slice is used. -/
def augment (P : Params) (coins : ProbComp Ξ) : ProbComp (Ξ × P.BindTable) := do
  let x ← coins
  let U ← ProbComp.uniform P.BindTable
  return (x,U)

def shadowRun (sid : Sid) (bank : M.State → Setup P Sid) (stop : I → M.State → Bool)
    (coins : ProbComp Ξ) (states : Ξ → P.Salt → M.State)
    (Y : Program P Sid W LI Rep α) (ρ : DeviceState (Wires.card W) Ref Unit) : PMF α :=
  let init : ProbComp (State M) := do
    let x ← augment P coins
    let n ← ProbComp.uniform P.Salt
    return shadow M x.2 (states x.1) n
  (machine M sid bank stop init).run Y ρ

theorem distance_fresh (sid : Sid)
    (bank : M.State → Setup P Sid) (stop : I → M.State → Bool)
    (allowed : (P.Salt → M.State) → Setup P Sid → Prop)
    (banks : ∀ f g, allowed f g → ∀ n, bank (f n) = g) (prefixes : PrefixSteps M allowed stop)
    (writes : WriteSteps M allowed) (gate : Gate M bank)
    (coins : ProbComp Ξ) (states : Ξ → P.Salt → M.State) (table : Ξ → Setup P Sid)
    (start : ∀ x, allowed (states x) (table x))
    (hi : M.init.eval = coins.eval.bind fun x =>
      (Cslib.Probability.PMF.uniformOfFintype P.Salt).map (states x))
    (Y : Program P Sid W LI Rep α)
    {Q : ℕ} (hQ : OracleComp.IsCostBounded (portCost (cost (I := I))) Y Q)
    (ρ : DeviceState (Wires.card W) Ref Unit) (E : Set α) :
    |((shadowRun M sid bank stop coins states Y ρ).toOuterMeasure E).toReal -
      ((M.run Y ρ).toOuterMeasure E).toReal| ≤ 2 * Q / √(Fintype.card P.Salt) := by
  refine distance M sid bank stop allowed banks prefixes writes gate (augment P coins)
    (fun x => states x.1) (fun x => table x.1) Prod.snd (fun x => start x.1) ?_ Y hQ ρ E
  simp only [augment, ProbComp.eval_bind, ProbComp.eval_pure, PMF.bind_bind, PMF.pure_bind,
    PMF.bind_const, hi]

end EchoOT.BatchOT.Global.AuthenticatedShadow
