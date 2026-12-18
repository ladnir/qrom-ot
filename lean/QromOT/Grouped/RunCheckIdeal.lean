import QromOT.Grouped.IdealClock

/-! # Replaying the complete ideal execution with a corrupt sender -/

noncomputable section
namespace QromOT.BatchOT.Grouped.Shape.Encoding
open Cslib Cslib.Quantum Cslib.Crypto.Protocols.UC Cslib.Crypto.Protocols.UC.Quantum
open Cslib.Crypto.Protocols.UC.Quantum.ProgrammableRO (State)
open QromOT.BatchOTq
set_option synthInstance.maxSize 2400
set_option maxHeartbeats 900000
variable {P : Params} {S : Shape P}

namespace Checkpoint
variable {Sid W Ref : Type} [DecidableEq Sid] (sid : Sid)
    (T U : S.Table) (t : Sim.Tape S) [LocalCodec S.codec]

def states (x : Trace S) (g : State Sid S.Value) : Sim.Memory S × Sim.World S Sid :=
  (toIdeal U t x,toOT U t x,g)

theorem move_ideal (hu : U = patched T t.k t.z t.keys)
    (i : _) (x : Trace S) (g : State Sid S.Value) (ht : localTable sid g = scene T U x) :
    let y := step t.k (idealRule U t) i x
    ∃ g', (plainIdeal sid {0} (Sim.single {0})).classical i (states U t x g) =
      PMF.pure (y.1,states U t y.2 g') ∧ localTable sid g' = scene T U y.2 ∧ ForeignEq sid g' g := by
  cases x with
  | inl m =>
    rcases i with ⟨j,u⟩|⟨_,_⟩|q
    · refine ⟨g,?_,?_,ForeignEq.refl _ _⟩
      · rcases m with ⟨b,_|_,v⟩ <;> fin_cases j <;> cases u <;> rfl
      · fin_cases j <;> cases u <;> exact ht
    · exact ⟨g,rfl,ht,ForeignEq.refl _ _⟩
    · obtain ⟨g',ha,hb,hc⟩ := net_ideal T U t sid g hu q m ht
      refine ⟨g',?_,?_,hc⟩
      · dsimp only [plainIdeal,states,toIdeal,toOT,Sum.elim_inl,step,pre]
        unfold Sim.Executes at ha
        rw [ha,PMF.pure_map]
        cases beforeNet t.k q m with
        | inl y => cases y; rfl
        | inr a => rfl
      · dsimp only [step,pre]
        cases he : beforeNet t.k q m <;> rw [he] at hb <;> exact hb
  | inr m =>
    rcases i with ⟨j,u⟩|⟨_,_⟩|q
    · refine ⟨g,?_,ht,ForeignEq.refl _ _⟩
      fin_cases j
      · rfl
      dsimp only [plainIdeal,states,toOT,Sum.elim_inr,step,post,afterOT,idealRule]
      cases u <;> cases Sim.validate t U (U ⟨.first,t.k⟩) m.req.1 <;> cases m.payload <;> rfl
    · exact ⟨g,rfl,ht,ForeignEq.refl _ _⟩
    · refine ⟨g,?_,ht,ForeignEq.refl _ _⟩
      have a := net_after U t sid g q m ht
      dsimp only [plainIdeal,states,toIdeal,toOT,Sum.elim_inr,step,post]
      unfold Sim.Executes at a
      rw [a,PMF.pure_map]

theorem implements_ideal (hu : U = patched T t.k t.z t.keys) :
    Implements sid {0} (plainIdeal sid {0} (Sim.single {0})) (scene T U)
      (step t.k (idealRule U t))
      (fun x m => m = states U t x m.2.2 ∧ localTable sid m.2.2 = scene T U x) := by
  constructor
  · exact fun _ _ h => h.2
  · rintro i x ⟨m,b,g⟩ ⟨h,hg⟩
    obtain ⟨g',ha,hb,hc⟩ := move_ideal sid T U t hu i x g hg
    rw [h]
    exact ⟨_,ha,⟨rfl,hb⟩,hc⟩
  · rintro c w x ⟨m,b,g⟩ ⟨h,hg⟩ hc
    rw [h]
    exact ⟨⟨rfl,(preserved sid {0} g c hc w).trans hg⟩,rfl⟩

variable [Wires W] [Fintype Ref] [DecidableEq Ref]
  (E : S.Encoding Sid) (Y : E.CallerProgram W Bool) (ρ : Device W Ref)

theorem continue_ideal (ok : E.allowed sid {0} Y)
    (B : Base S Sid) (V : S.Table) (hu : U = patched T t.k t.z t.keys) :
    E.play (plainIdeal sid {0} (Sim.single {0})) (PMF.pure (⟨t,.start,none,none⟩,{},fresh sid B T)) Y ρ =
      closed (E.compile sid (scene T U) (step t.k (idealRule U t)) Y (.inl {}) (fresh sid B V)) ρ := by
  unfold play
  rw [PMF.pure_bind]
  exact (implements_ideal sid T U t hu).law E Y ok
    (.inl {}) _ ⟨rfl,local_fresh _ _ _⟩ _ (foreign_fresh _ _ _ _) ρ

end Checkpoint
end QromOT.BatchOT.Grouped.Shape.Encoding
