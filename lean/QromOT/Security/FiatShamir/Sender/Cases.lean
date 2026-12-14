import QromOT.Security.FiatShamir.Key.Trial
import QromOT.Concrete.FiatShamirInstances
import CslibFrontier.Crypto.Protocols.UC.Quantum.PortBudget

/-! # The native four-round sender case for the two benchmark profiles -/
noncomputable section
namespace QromOT.BatchOT.FS
open QromOT.BatchOTq Cslib Cslib.Quantum CorruptSender
open Cslib.Crypto.Protocols.UC Cslib.Crypto.Protocols.UC.Quantum
variable {P : Params} [Nonempty P.Table] [Nonempty P.Seed] [Nonempty P.OutSeed]
    [Nonempty {Δ : P.L // P.π Δ = 1}] [Nonempty P.Salt] [Nonempty P.Offset] [Nonempty P.OutSalt]
    [Nonempty P.RowPub]

/-- A bound on the actual CSLib UC experiments for corrupt sender, with the
reduction tested on the two worlds of the public-key game. -/
def NativeSenderCase (encS : ProbComp P.EncCoins) (keyS : ProbComp P.KeyCoins) (cfg : SimConfig P) : Prop :=
  ∀ {Q R : Type} {L : ℕ → Q → Type} (A : SenderSim.RealAdv P Q R L)
    (Z : QEnvironment 2 (BatchInput P) (OTOutput P.Output) Q R (fun _ => LP P) L)
    (pA pZ : Polynomial ℕ), A.PolyBounded pA → Z.PolyBounded pZ → ∀ κ z,
    let Y := ProbOracleComp.simulate (senderCall (P := P) (W := Z.Reg κ ⊕ A.Reg κ))
      ((((A κ {0}).liftRight (LP P) (partySpec 2 (BatchInput P) (OTOutput P.Output))).host (Z.Reg κ)).link (Z κ z))
    let D := keyProgram encS keyS κ Y
    let ψ := zeroExtend (Z.init κ z) (Wires.card (A.Reg κ))
    let game := Sender.KeyGame P keyS
    |((qExec (protocol P encS keyS) A {0} Z κ z) true).toReal -
      ((qExec ((fbatchOT P).toQ (LP := fun _ => LP P) (LB := fun _ _ => Empty)).toQProtocol
        (SenderSim.adversary A keyS cfg) {0} Z κ z) true).toReal| ≤
      |(((game.right κ).run D ψ) true).toReal - (((game.left κ).run D ψ) true).toReal| +
        fsLoss ((countPoly pA pZ).eval κ) (1/2^41)

theorem nativeSenderCase (hpad : ∀ x : P.Pad, x+x=0) (encS : ProbComp P.EncCoins)
    (keyS : ProbComp P.KeyCoins) (cfg : SimConfig P) (rows : ∀ i, i ∈ cfg.rows) (solve : cfg.solve.Correct)
    (bound : ∀ n k, FirstCheckWithRank P (fun _ _ _ => Function.curry k) (1/2^41) (SenderSim.programmed n k)) :
    NativeSenderCase encS keyS cfg := by
  intro Q R L A Z pA pZ hA hZ κ z Y D ψ game
  have hc (q : SenderSim.RPort P) : routedBindCost q ≤ 1 := by
    rcases q with _ | _ | q
    · exact Nat.zero_le 1
    · exact Nat.zero_le 1
    · cases q <;> first | exact Nat.zero_le 1 | exact Nat.le_refl 1
  have cost := isCostBounded_portCost_exec hA hZ hc κ {0} z
  have h := senderExecution A hpad encS keyS κ cfg rows solve (by positivity : (0:ℝ) ≤ 1/2^41)
    bound (Z κ z) (Z.init κ z) _ cost
  have right := nativeKeyTrial encS keyS κ Y ψ (Sender.keyUniform P)
  have left := nativeKeyTrial encS keyS κ Y ψ (Sender.keyReal P keyS)
  change _ ≤ |((((Sender.keyWorld P (Sender.keyUniform P) κ).run (keyProgram encS keyS κ Y) ψ) true).toReal) -
    ((((Sender.keyWorld P (Sender.keyReal P keyS) κ).run (keyProgram encS keyS κ Y) ψ) true).toReal)| + _
  rw [right,left]
  exact h

open QromOT.BatchOTq.Final.Batch169
open CorruptSender.Batch169 (finSolver finSolver_sound finSolver_complete)

/-- The simulator uses 169 unknowns and the actual 3,200 FS checks. -/
def refSimConfig : SimConfig reference where
  rows := List.finRange 169
  checks := List.finRange 3200
  solve := finSolver (m := 3200) (n := 169)
  keyMuls := 6

def compactSimConfig : SimConfig compact where
  rows := List.finRange 169
  checks := List.finRange 3200
  solve := finSolver (m := 3200) (n := 169)
  keyMuls := 6

section
local instance : Nonempty reference.Seed := inferInstanceAs (Nonempty Instance.batch169.Seed)
local instance : Nonempty reference.OutSeed := inferInstanceAs (Nonempty Instance.batch169.OutSeed)
local instance : Nonempty reference.Salt := inferInstanceAs (Nonempty Instance.batch169.Salt)
local instance : Nonempty reference.Offset := inferInstanceAs (Nonempty Instance.batch169.Offset)
local instance : Nonempty reference.OutSalt := inferInstanceAs (Nonempty Instance.batch169.OutSalt)
local instance : Nonempty reference.RowPub := inferInstanceAs (Nonempty Instance.batch169.RowPub)
local instance : Nonempty {Δ : reference.L // reference.π Δ = 1} := inferInstanceAs (Nonempty {Δ : Instance.batch169.L // Instance.batch169.π Δ = 1})

theorem referenceSenderCase : NativeSenderCase (P := reference) encS169 keyS169 refSimConfig := by
  apply nativeSenderCase (P := reference) hpad169
  · exact fun i => List.mem_finRange i
  · dsimp only [refSimConfig]
    exact fun _ _ _ => ⟨fun _ h => finSolver_sound h, fun h => finSolver_complete h⟩
  · exact SenderSim.referenceProgrammed
end

section
local instance : Nonempty compact.Seed := inferInstanceAs (Nonempty Soft169.profile.Seed)
local instance : Nonempty compact.OutSeed := inferInstanceAs (Nonempty Soft169.profile.OutSeed)
local instance : Nonempty compact.Salt := inferInstanceAs (Nonempty Soft169.profile.Salt)
local instance : Nonempty compact.Offset := inferInstanceAs (Nonempty Soft169.profile.Offset)
local instance : Nonempty compact.OutSalt := inferInstanceAs (Nonempty Soft169.profile.OutSalt)
local instance : Nonempty compact.RowPub := inferInstanceAs (Nonempty Soft169.profile.RowPub)
local instance : Nonempty {Δ : compact.L // compact.π Δ = 1} := inferInstanceAs (Nonempty {Δ : Soft169.profile.L // Soft169.profile.π Δ = 1})

theorem compactSenderCase : NativeSenderCase (P := compact) Soft169.encS Soft169.keyS compactSimConfig := by
  apply nativeSenderCase (P := compact) (fun x => funext fun i => zmod2_add_self (x i))
  · exact fun i => List.mem_finRange i
  · dsimp only [compactSimConfig]
    exact fun _ _ _ => ⟨fun _ h => finSolver_sound h, fun h => finSolver_complete h⟩
  · exact SenderSim.compactProgrammed
end

end QromOT.BatchOT.FS
