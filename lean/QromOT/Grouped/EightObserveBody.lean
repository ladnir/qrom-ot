import QromOT.Grouped.EightFSBank
import QromOT.Grouped.EightSceneLocal

/-! # Measuring only the classical packet selected for verification -/

noncomputable section
namespace QromOT.BatchOT.Grouped.Eight.Suite.Encoding
open Cslib Cslib.Quantum Cslib.Crypto.Protocols.UC Cslib.Crypto.Protocols.UC.Quantum
open Cslib.Crypto.Protocols.UC.Quantum.ProgrammableRO (State)
open Protocol QromOT.BatchOTq SenderGame
set_option synthInstance.maxSize 3000
set_option maxHeartbeats 1800000
variable {S : Suite}

namespace Checkpoint
open Cslib.Crypto.Protocols.UC.Quantum.OracleHistory
open scoped Classical
variable {Sid W : Type} [DecidableEq Sid] (E : S.Encoding Sid) (sid : Sid)
  (T : S.Book) (k : S.KeysMsg) (Y : E.CallerProgram W Bool) (g : GlobalState S Sid)

def detect : E.Route W (Before S) Bool (Option (Body S.G)) := fun i _ m _ =>
  match pre k i m with
  | .inl y => .inl y
  | .inr (a,_) => .inr (some a.1.1)

def monitor (m : Before S) :=
  E.compileWith sid (fun _ => T) (detect E k) (fun _ => none) Y m g

theorem projection (m : Before S) :
    (mark <$> cut E sid T k Y m g) = monitor E sid T k Y g m := by
  unfold cut monitor
  induction Y using OracleComp.induction generalizing m g with
  | pure => rfl
  | query_bind q next ih =>
    change (mark <$> E.compileWith _ _ _ _ (.liftBind q next) _ _) =
      E.compileWith _ _ _ _ (.liftBind q next) _ _
    rcases q with n|op|⟨i|⟨c,_|ws⟩,e⟩ <;> rw [compileWith,compileWith]
    · exact congrArg (PFunctor.FreeM.liftBind _) (funext fun a => ih a _ _)
    · exact congrArg (PFunctor.FreeM.liftBind _) (funext fun a => ih a _ _)
    · dsimp only [suspend,detect]
      cases pre k i m with
      | inl y => exact ih y.1 g y.2
      | inr a => cases a; rfl
    · exact congrArg (PFunctor.FreeM.liftBind _) (funext fun _ => ih () _ _)
    · exact ih _ _ _

def pick : S.Address → Option (Body S.G)
  | ⟨.bind,L⟩ => some L
  | _ => none

variable [Wires W] (Ref : Type) [Fintype Ref] [DecidableEq Ref]

theorem monitor_local (z : S.Masks) (K : SenderGame.Secrets S)
    (t : SeedSlices S) (F : Challenges) {Q : ℕ} (h : OracleComp.IsCostBounded (E.count W) Y Q) :
    TableLocal (Val := fun _ : (Body S.G) => Digest) Ref Q
      (fun H => monitor E sid (patched (fsWrite T (t,F,H)) k z K) k Y g {}) := by
  refine local_compile E sid Ref pick (fun H _ => patched (fsWrite T (t,F,H)) k z K)
    ?_ (detect E k) (fun _ => none) Y {} g h
  intro m a H H' ha
  unfold patched program
  change put k z (fsWrite T (t,F,H)) (prescribe k z (publicAt T K)) a =
    put k z (fsWrite T (t,F,H')) (prescribe k z (publicAt T K)) a
  rw [put_fs,put_fs]
  obtain ⟨u,i⟩ := a
  cases u <;> first | rfl | exact ha i rfl

theorem mark_law (ρ : Device W Ref) :
    (snapshot E sid T k Y g ρ).map (mark ∘ Prod.fst) =
      closed (monitor E sid T k Y g {}) ρ := by
  unfold closed snapshot
  rw [← projection,ProbOracleComp.runWith_map,PMF.map_comp]
  rfl

end Checkpoint
end QromOT.BatchOT.Grouped.Eight.Suite.Encoding
