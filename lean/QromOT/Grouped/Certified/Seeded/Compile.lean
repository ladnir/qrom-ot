import QromOT.Grouped.Certified.Seeded.Steps
import QromOT.Grouped.SceneLocal
import QromOT.Grouped.SceneLaw
import QromOT.Grouped.RealRun
import QromOT.Grouped.Globals

/-! # The plain execution is a table-local closed program

`play_plain`: the plain real model at a fixed local table `T` (`plainReal`, the normal form of
the live machines) is the closed program `E.compile sid (fun _ => T) (act C T) Y st g`, in which
the caller's public evaluations are coherent table queries and every honest activation is the
deterministic transition `networkAt T`.

`compile_local`: as a function of a uniform table `T`, overwritten pointwise by `W` before the run
(reprogramming, patches), this program is table-local with budget `Q + budget S st`, where `Q`
bounds the caller's public evaluations (`E.count`) and `budget S st ≤ honestReads S` bounds all
classical reads of both honest parties (`Steps.lean`). Overwritten cells cost nothing: a read of
`W T` at `x` is a read of `T` at `x` or of nothing.
-/
noncomputable section
namespace QromOT.BatchOT.Grouped.Lattice.Certified.Seeded
open Cslib Cslib.Quantum Cslib.Crypto.Protocols.UC Cslib.Crypto.Protocols.UC.Quantum
open Cslib.Crypto.Protocols.UC.Quantum.ProgrammableRO (State)
open Cslib.Quantum.TableRegister Cslib.Crypto.Protocols.UC.Quantum.FreshPair
open Cslib.Quantum.PurifiedOracle
open QromOT.BatchOTq QromOT.BatchOT.Grouped.Shape QromOT.BatchOT.Grouped.Shape.Encoding
open scoped Classical

variable {P : Params} {S : Shape P} [LocalCodec S.codec]

/-- The honest transitions of the plain model at the local table `T`. -/
def act (C : Finset (Fin 2)) (T : S.Table) : Action S S.Memory
  | .inl (i, x) => fun st => party C i x st
  | .inr (.inl _) => fun st => (.inl none, st)
  | .inr (.inr q) => fun st => let y := networkAt T C q st; (.inr y.1, y.2)

variable {Sid : Type} [DecidableEq Sid] (E : S.Encoding Sid) (sid : Sid)

omit [LocalCodec S.codec] in
theorem implements_plain (C : Finset (Fin 2)) (T : S.Table) :
    Implements sid C (plainReal sid C S) (fun _ => T) (act C T)
      (fun x m => m.1 = x ∧ localTable sid m.2 = T) := by
  constructor
  · exact fun _ _ h => h.2
  · rintro i x ⟨m, g⟩ ⟨rfl, hg⟩
    refine ⟨((act C T i m).2, g), ?_, ⟨rfl, hg⟩, ForeignEq.refl _ _⟩
    subst T
    rcases i with ⟨j, u⟩ | _ | q <;> rfl
  · rintro c w x ⟨m, g⟩ ⟨hm, hg⟩ hc
    exact ⟨⟨hm, (preserved sid C g c hc w).trans hg⟩, rfl⟩

variable {W Ref α : Type} [Wires W] [Fintype Ref] [DecidableEq Ref]

omit [LocalCodec S.codec] in
/-- **The plain run at a fixed local table is a closed program.** The foreign part of the global
state may be replaced by any state agreeing with it away from the session. -/
theorem play_plain (C : Finset (Fin 2)) (Y : E.CallerProgram W α) (ok : E.allowed sid C Y)
    (st : S.Memory) (B : Base S Sid) (T : S.Table) (g : GlobalState S Sid)
    (hg : ForeignEq sid (fresh sid B T) g) (ρ : Device W Ref) :
    E.play (plainReal sid C S) (PMF.pure (st, fresh sid B T)) Y ρ =
      closed (E.compile sid (fun _ => T) (act C T) Y st g) ρ := by
  unfold play
  rw [PMF.pure_bind]
  exact (implements_plain sid C T).law E Y ok st (st, fresh sid B T) ⟨rfl, local_fresh _ _ _⟩ g hg ρ

variable [∀ x, Nonempty (S.Value x)] {Wt : S.Table → S.Table}

omit [DecidableEq Sid] in
/-- One honest network activation, then a table-local continuation. -/
theorem network_local (hW : Pointwise Wt) (C : Finset (Fin 2)) (q : S.Schedule) (st : S.Memory)
    {Q : ℕ} {K : S.Step → S.Table → ProbOracleComp (ClosedPorts W) α}
    (hK : ∀ b, TableLocal (Val := S.Value) Ref (Q + budget S b.2) (K b)) :
    TableLocal (Val := S.Value) Ref (Q + budget S st)
      (fun T => K (networkAt (Wt T) C q st) T) := by
  obtain ⟨n, hn, hr⟩ := network_step C q st
  have e : (fun T => K (networkAt (Wt T) C q st) T) =
      fun T => K (val (Wt T) (network C q st)) T :=
    funext fun T => by rw [hr.val_eq (network_returns (Wt T) C q st)]
  rw [e]
  exact .mono (by omega) (code_local hW hr (q := Q + (budget S st - n)) fun b hb =>
    (hK b).mono (by omega))

/-- **The plain run is table-local in the uniform table** (before the pointwise overwrite `Wt`),
with the caller's evaluations and all honest reads in the budget. -/
theorem compile_local (hW : Pointwise Wt) (C : Finset (Fin 2)) (Y : E.CallerProgram W α)
    (st : S.Memory) (g : GlobalState S Sid) {Q : ℕ}
    (h : OracleComp.IsCostBounded (E.count W) Y Q) :
    TableLocal (Val := S.Value) Ref (Q + budget S st)
      (fun T => E.compile sid (fun _ => Wt T) (act C (Wt T)) Y st g) := by
  induction Y using OracleComp.induction generalizing st g Q with
  | pure a => exact .pure a
  | query_bind q next ih =>
    change OracleComp.IsCostBounded _ (.liftBind q next : E.CallerProgram W α) _ at h
    obtain ⟨hle, hcont⟩ := OracleComp.IsCostBounded.liftBind_iff.mp h
    change TableLocal _ _ (fun T => E.compileWith sid (fun _ => Wt T)
      (fun i _ x _ => .inl (act C (Wt T) i x)) id (.liftBind q next) st g)
    rcases q with n|⟨l,e,u|_⟩|⟨i|⟨c,_|ws⟩,e⟩ <;> simp only [compileWith]
    · exact .sample n _ (fun a => ih a _ _ (hcont a))
    · exact .same e u _ (ih () _ _ (hcont ()))
    · exact .measure e _ (fun a => ih a _ _ (hcont a))
    · rcases i with ⟨j, x⟩ | _ | q
      · have h' := ih (party C j x st).1 (party C j x st).2 g (hcont _)
        rw [party_budget] at h'
        exact h'
      · exact ih _ _ g (hcont _)
      · exact network_local hW C q st
          (K := fun b T => E.compileWith sid (fun _ => Wt T)
            (fun i _ x _ => .inl (act C (Wt T) i x)) id (next (.inr b.1)) b.2 g)
          fun b => ih _ _ g (hcont _)
    · change 1 ≤ Q at hle
      refine .mono (by omega : Q - 1 + budget S st + 1 ≤ Q + budget S st) ?_
      refine .query e (fun H => xorGate (E.answerAt sid (Wt H)
        (g.answer E.answer E.address.dec))) _
        (isLocalKraus_placedGate Ref e (local_eval E sid some (fun H (_ : S.Memory) => Wt H)
          (fun _ a H H' h => hW H H' a (h a rfl)) st g)) _ (ih () st g (hcont ()))
    · exact ih _ st _ (hcont _)

end QromOT.BatchOT.Grouped.Lattice.Certified.Seeded
