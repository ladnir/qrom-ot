import QromOT.Grouped.SceneLocal
import QromOT.Grouped.ClosedPair
import QromOT.Grouped.EightPadLift
import QromOT.Grouped.SaltedEight

/-! # Locality of the first packet under adaptive table reads -/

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

open Cslib.Quantum.PurifiedOracle Cslib.Quantum.TableRegister
open Cslib.Crypto.Protocols.UC.Quantum.FreshPair

def projectKey : Exit E W → Option S.KeysMsg
  | .inl _ => none
  | .inr p => some p.key

def viewPacket (n : Nonce) (f : S.Book → Strategy S) (Y : E.CallerProgram W Bool)
    (x : Log S) (g : GlobalState S Sid) (T : S.Book) :=
  projectKey E <$> cut E sid (conceal T n) (f T) Y x g

variable [Wires W] [Fintype Ref] [DecidableEq Ref]

theorem view_packet_closed (n : Nonce) (f : S.Book → Strategy S)
    (Y : E.CallerProgram W Bool) (g : GlobalState S Sid) (ρ : Device W Ref) (T : S.Book) :
    closed (viewPacket E sid n f Y {} g T) ρ =
      weight E sid (conceal T n) (f T) Y g ρ := by
  simp only [closed,viewPacket,ProbOracleComp.runWith_map,PMF.map_comp,weight,law]
  congr 1
  funext a
  rcases a with ⟨_|_,_⟩ <;> rfl

def cell (u : Word E.address.width) : Option S.Address :=
  match E.address.dec u with
  | some (t,x) => if t = sid then some x else none
  | none => none

theorem local_gate (n : Nonce) (g : GlobalState S Sid) :
    IsLocalKraus (fun (_ : Unit) (H : S.Book) =>
      (xorGate (E.answerAt sid (conceal H n) (g.answer E.answer E.address.dec)) :
        Matrix (Word E.Width) (Word E.Width) ℂ))
      (addrProj (b := E.width) (cell E sid)) := by
  refine isLocalKraus_xorGate _ _ ?_
  intro u H H' h
  unfold cell at h
  unfold answerAt
  cases hu : E.address.dec u with
  | none => rfl
  | some a =>
    obtain ⟨t,a⟩ := a
    by_cases he : t = sid
    · subst t
      have eq := h a (by simp [hu])
      have hh : conceal H n a = conceal H' n a := by
        rcases a with ⟨p,i⟩
        cases p <;> simp only [conceal,eq]
      simp only [↓reduceIte,hh]
    · simp [he]

/-- The response strategy may depend on the whole book. No reply is released
before the cut, so that dependence does not cost a read. -/
theorem view_local (n : Nonce) (f : S.Book → Strategy S) (base : Strategy S)
    (Y : E.CallerProgram W Bool) (x : Log S) (g : GlobalState S Sid) {Q : ℕ}
    (h : OracleComp.IsCostBounded (E.count W) Y Q) :
    TableLocal (Val := S.Value) Ref Q (viewPacket E sid n f Y x g) := by
  induction Y using OracleComp.induction generalizing x g Q with
  | pure a => exact .pure none
  | query_bind q next ih =>
    change OracleComp.IsCostBounded _ (.liftBind q next : E.CallerProgram W Bool) _ at h
    obtain ⟨hle,hcont⟩ := OracleComp.IsCostBounded.liftBind_iff.mp h
    change TableLocal _ _ (fun T => viewPacket E sid n f (.liftBind q next) x g T)
    rcases q with n'|⟨l,e,u|_⟩|⟨i|⟨c,_|ws⟩,e⟩ <;> simp only [viewPacket,cut,compileWith]
    · exact .sample n' _ (fun a => ih a _ _ (hcont a))
    · exact .same e u _ (ih () _ _ (hcont ()))
    · exact .measure e _ (fun a => ih a _ _ (hcont a))
    · by_cases hk : keyOf (action base i x).2 = none
      · have same (T : S.Book) : action (f T) i x = action base i x := by
          symm
          apply step_eq
          revert hk
          generalize (action base i x).2 = y
          rcases y with ⟨_|_|_,_⟩ <;> simp [keyOf,outbox]
        simp only [suspend,same,hk,↓reduceDIte]
        exact ih _ _ _ (hcont _)
      · simp only [suspend,step_state _ base i x,hk,↓reduceDIte]
        exact .pure (some ((keyOf (action base i x).2).get (Option.isSome_iff_ne_none.mpr hk)))
    · change 1 ≤ Q at hle
      refine .mono (Nat.sub_add_cancel hle).le ?_
      refine .query e (fun H => xorGate (E.answerAt sid (conceal H n)
        (g.answer E.answer E.address.dec))) _
        (isLocalKraus_placedGate Ref e (local_gate E sid n g)) _ (ih () x g (hcont ()))
    · exact ih _ x _ (hcont _)

end Stop
end QromOT.BatchOT.Grouped.Eight.Suite.Encoding.Transcript.MaskGame
