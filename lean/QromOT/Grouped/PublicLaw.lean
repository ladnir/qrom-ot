import QromOT.Grouped.Shadow
import QromOT.Grouped.Trial
/-! # Matching both native executions to the public schedule -/
noncomputable section
namespace QromOT.BatchOT.Grouped.Shape.Encoding
open Cslib Cslib.Quantum Cslib.Crypto.Protocols.UC Cslib.Crypto.Protocols.UC.Quantum
open Cslib.Crypto.Protocols.UC.Quantum.ProgrammableRO (State)
open QromOT.BatchOTq
set_option synthInstance.maxSize 2400
set_option maxHeartbeats 340000
variable {P : Params} {S : Shape P}

namespace PublicRun
open Finset Cslib.Probability.PMF
open scoped Classical BigOperators
local notation "𝒰" => Cslib.Probability.PMF.uniformOfFintype


variable (T : S.Table) (r : S.Receiver) (s : S.Sender)
    {Sid : Type} [DecidableEq Sid] (sid : Sid) (hc : Correct T r s)
include hc in
theorem implementation :
    Implements sid ∅ (plainReal sid ∅ S) (fun _ => T) (act (realBook T r s))
      (fun x m => m.1 = memory T r s x ∧ localTable sid m.2 = T) := by
  constructor
  · exact fun _ _ h => h.2
  · rintro i x ⟨m,g⟩ ⟨h,hg⟩
    change m = _ at h
    subst m
    change localTable sid g = T at hg
    refine ⟨(_,g),?_,⟨rfl,hg⟩,ForeignEq.refl _ _⟩
    rcases i with ⟨j,u⟩|⟨_,_⟩|q
    · simp only [plainReal,party_step,act]
      rfl
    · rfl
    · dsimp only [plainReal]
      rw [hg,network_step _ _ _ hc]
      cases q <;> rfl
  · exact fun c w _ m h ha => ⟨⟨h.1,(preserved sid ∅ m.2 c ha w).trans h.2⟩,rfl⟩

include hc in
theorem simulation [LocalCodec S.codec] :
    Implements sid ∅ (plainIdeal sid ∅ (Sim.honest (S := S))) (fun _ => T)
      (act (hidden (realBook T r s)))
      (fun x m => m.2.1 = x.ideal ∧ refresh x m.1 = shadow T r s x ∧ localTable sid m.2.2 = T) := by
  constructor
  · exact fun _ _ h => h.2.2
  · rintro i x ⟨m,b,g⟩ ⟨h,hm,hg⟩
    change b = _ at h
    subst b
    rcases i with ⟨j,u⟩|⟨_,_⟩|q
    · exact ⟨(m,(inputStep j u x.ideal).2,g),rfl,⟨(input_ideal j u x).symm,
        refresh_party T r s x j u m hm,hg⟩,ForeignEq.refl _ _⟩
    · exact ⟨_,rfl,⟨rfl,hm,hg⟩,ForeignEq.refl _ _⟩
    · have he := mirror T r s x sid g q m hm hg hc
      refine ⟨(shadow T r s (next q x),(next q x).ideal,g),?_,?_,ForeignEq.refl _ _⟩
      · unfold Sim.Executes at he
        dsimp only [plainIdeal]
        rw [he,PMF.pure_map]
        rfl
      · cases q <;> exact ⟨rfl,refresh_shadow T r s _,hg⟩
  · exact fun c w _ m h ha =>
      ⟨⟨h.1,h.2.1,(preserved sid ∅ m.2.2 c ha w).trans h.2.2⟩,rfl⟩

variable {W Ref : Type} [Wires W] [Fintype Ref] [DecidableEq Ref]
    (E : S.Encoding Sid) (Y : E.CallerProgram W Bool) (ρ : Device W Ref) (B : Base S Sid)
    (ok : E.allowed sid ∅ Y)

def showBook (F : Book S) :=
  closed (E.compile sid (fun _ => T) (act F) Y (.start none none) (Checkpoint.ambient sid B)) ρ

def actual :=
  E.play (plainReal sid ∅ S) (PMF.pure ({r,s},fresh sid B T)) Y ρ

def dummy [LocalCodec S.codec] :=
  E.play (plainIdeal sid ∅ (Sim.honest (S := S))) (PMF.pure ({r,s},{},fresh sid B T)) Y ρ

include hc ok in
theorem actual_eq : actual T r s sid E Y ρ B = showBook T sid E Y ρ B (realBook T r s) := by
  unfold actual play
  rw [PMF.pure_bind]
  exact (implementation T r s sid hc).law E Y ok (.start none none) _
    ⟨rfl,local_fresh _ _ _⟩ _ (foreign_fresh _ _ _ _) ρ

include hc ok in
theorem dummy_eq [LocalCodec S.codec] :
    dummy T r s sid E Y ρ B = showBook T sid E Y ρ B (hidden (realBook T r s)) := by
  unfold dummy play
  rw [PMF.pure_bind]
  exact (simulation T r s sid hc).law E Y ok (.start none none) _
    ⟨rfl,rfl,local_fresh _ _ _⟩ _ (foreign_fresh _ _ _ _) ρ

end PublicRun
end QromOT.BatchOT.Grouped.Shape.Encoding
