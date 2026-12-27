import QromOT.Grouped.EightReceiverSuffix
import QromOT.Grouped.SaltedEight

/-! # Coherent pad queries for any classical scheduling state -/

noncomputable section
namespace QromOT.BatchOT.Grouped.Eight.Suite.Encoding.Transcript.MaskGame
open Cslib Cslib.Quantum Cslib.Crypto.Protocols.UC Cslib.Crypto.Protocols.UC.Quantum
open Cslib.Crypto.Protocols.UC.Quantum.ProgrammableRO (State)
open QromOT.BatchOT.Global.AuthenticatedAbsorb
open QromOT.BatchOT.Grouped.Eight.Ring Protocol
open Cslib.Probability.PMF Finset
open scoped BigOperators Classical
local notation "𝒰" => Cslib.Probability.PMF.uniformOfFintype
set_option synthInstance.maxSize 3000
set_option maxHeartbeats 1800000

variable {S : Suite}
namespace Stop

variable {Sid W Ref : Type} [DecidableEq Sid] (E : S.Encoding Sid) (sid : Sid)

abbrev Rest := GlobalState S Sid → PadSwap.Query E.address.width E.width

variable {X : Type} (rest : Rest E) (f : Action S X)

def route : E.CallerProgram W Bool → X → GlobalState S Sid →
    PadSwap.Prog E.address.width E.width W Bool
  | .pure a,_,_ => pure a
  | .liftBind (.inl n) next,x,g =>
    .liftBind (.inl n) fun r => route (next r) x g
  | .liftBind (.inr (.inl op)) next,x,g =>
    .liftBind (.inr (.inl op)) fun r => route (next r) x g
  | .liftBind (.inr (.inr ⟨.inl i,_⟩)) next,x,g =>
    route (next (f i x).1) (f i x).2 g
  | .liftBind (.inr (.inr ⟨.inr (_, .eval),e⟩)) next,x,g =>
    .liftBind (.inr (.inr ⟨rest g,e⟩)) fun _ => route (next ()) x g
  | .liftBind (.inr (.inr ⟨.inr (who, .program ws),_⟩)) next,x,g =>
    route (next (g.program who ws).1) x (g.program who ws).2

theorem route_cost (Y : E.CallerProgram W Bool) (x : X) (g : GlobalState S Sid)
    {Q : ℕ} (hq : OracleComp.IsCostBounded (E.count W) Y Q) :
    OracleComp.IsCostBounded (portCost (fun _ : PadSwap.Query E.address.width E.width => 1))
      (route E rest f Y x g) Q := by
  induction Y using OracleComp.induction generalizing x g Q with
  | pure a => exact .pure _ _
  | query_bind q next ih =>
    change OracleComp.IsCostBounded _ (.liftBind q next : E.CallerProgram W Bool) _ at hq
    obtain ⟨hle,hcont⟩ := OracleComp.IsCostBounded.liftBind_iff.mp hq
    change OracleComp.IsCostBounded _ (route E rest f (.liftBind q next) x g) _
    rcases q with n|op|⟨i|⟨c,_|ws⟩,e⟩ <;> rw [route]
    · exact OracleComp.IsCostBounded.liftBind_iff.mpr ⟨hle,fun a => ih a x g (hcont a)⟩
    · exact OracleComp.IsCostBounded.liftBind_iff.mpr ⟨hle,fun a => ih a x g (hcont a)⟩
    · exact ih _ _ _ (hcont _)
    · exact OracleComp.IsCostBounded.liftBind_iff.mpr ⟨hle,fun _ => ih () x g (hcont ())⟩
    · exact ih _ _ _ (hcont _)

variable {I K V : Type} (dec : Word E.address.width → Option (I × K))
    (enc : I → K → V → Word E.width) (U : I → K → V) (T : S.Book)
    (he : ∀ g, PadSwap.answer dec enc U (rest g) =
      E.answerAt sid T (g.answer E.answer E.address.dec))

private def step (q : _) (k : probOracleSpec (ClosedPorts (W ⊕ Empty)) q → SaltQuery.Closed W Bool) :
    SaltQuery.Closed W Bool := .liftBind q k

include he in
theorem route_calls (Y : E.CallerProgram W Bool) (x : X) (g : GlobalState S Sid) :
    SaltQuery.initial dec enc U (route E rest f Y x g) =
      ProbOracleComp.simulate (wireMap (Equiv.sumEmpty W Empty).symm.toEmbedding)
        (E.compile sid (fun _ => T) f Y x g) := by
  unfold compile
  induction Y using OracleComp.induction generalizing x g with
  | pure => rfl
  | query_bind q next ih =>
    change SaltQuery.initial _ _ _ (route _ _ _ (.liftBind q next) x g) =
      ProbOracleComp.simulate _ (E.compileWith _ _ _ _ (.liftBind q next) x g)
    rcases q with n|op|⟨i|⟨c,_|ws⟩,e⟩ <;> rw [route,compileWith]
    · exact congrArg (step (W := W) (.inl n)) (funext fun r => ih r x g)
    · exact congrArg (step (W := W) (.inr (.inl (op.map Function.Embedding.inl))))
        (funext fun r => ih r x g)
    · exact ih _ _ _
    · have h := congrArg (step (W := W)
        (.inr (.inl (E.gate sid W e T g |>.map Function.Embedding.inl))))
        (funext fun _ => ih () x g)
      refine Eq.trans ?_ h
      unfold gate
      rw [← he g]
      rfl
    · exact ih _ _ _

include he in
theorem route_score [Wires W] [Fintype Ref] [DecidableEq Ref] (ψ : Device W Ref)
    (Y : E.CallerProgram W Bool) (x : X) (g : GlobalState S Sid) :
    SaltQuery.score (relabelState (Equiv.sumEmpty W Empty).symm ψ)
      (SaltQuery.initial dec enc U (route E rest f Y x g)) =
    (closed (E.compile sid (fun _ => T) f Y x g) ψ true).toReal := by
  rw [route_calls E sid rest f dec enc U T he]
  unfold SaltQuery.score closed
  rw [runWith_closedHandler_wireMap_fst]

end Stop
end QromOT.BatchOT.Grouped.Eight.Suite.Encoding.Transcript.MaskGame
