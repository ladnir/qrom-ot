import QromOT.Grouped.Scene

/-! # Replacing the scheduled endpoint by its transcript -/

noncomputable section
namespace QromOT.BatchOT.Grouped.Shape.Encoding
open Cslib Cslib.Quantum Cslib.Crypto.Protocols.UC Cslib.Crypto.Protocols.UC.Quantum
open Cslib.Crypto.Protocols.UC.Quantum.ProgrammableRO (State)
open QromOT.BatchOTq
set_option synthInstance.maxSize 2400
set_option maxHeartbeats 900000
variable {P : Params} {S : Shape P}

variable {ι M X Sid W Ref α : Type} {I : ι → Type}

def observe (h : (i : ι) → M → PMF (I i × M)) (Y : ProbOracleComp I α) (s : M) :=
  (ProbOracleComp.runWith h Y s).map Prod.fst

theorem obs_draw (h : (i : ι) → M → PMF (I i × M)) (n : ℕ)
    (next : probOracleSpec I (.inl n) → ProbOracleComp I α) (s : M) :
    observe h (.liftBind (.inl n) next) s =
      (ProbComp.unifOracle n).bind fun a => observe h (next a) s := by
  unfold observe
  change (((ProbComp.unifOracle n).map (·,s)).bind
    fun a => ProbOracleComp.runWith h (next a.1) a.2).map Prod.fst = _
  rw [PMF.bind_map,PMF.map_bind]; rfl

theorem obs_step (h : (i : ι) → M → PMF (I i × M)) (q : ι)
    (next : I q → ProbOracleComp I α) (s : M) :
    observe h (.liftBind (.inr q) next) s =
      (h q s).bind fun a => observe h (next a.1) a.2 :=
  PMF.map_bind _ _ _

structure Implements [DecidableEq Sid] (sid : Sid) (C : Finset (Fin 2))
    (D : Model S Sid M) (view : X → S.Table) (act : Action S X)
    (rel : X → M → Prop) : Prop where
  table : ∀ x m, rel x m → localTable sid (D.oracle m) = view x
  move : ∀ i x m, rel x m → ∃ m', D.classical i m = PMF.pure ((act i x).1,m') ∧
    rel (act i x).2 m' ∧ ForeignEq sid (D.oracle m') (D.oracle m)
  write : ∀ c w x m, rel x m → c ∈ GlobalPort.outside (ProgrammableRO.held sid 2)
      ProgrammableRO.Position.party C →
    let g := ((D.oracle m).program c w).2
    rel x (D.update m g) ∧ D.oracle (D.update m g) = g

variable [DecidableEq Sid] [Wires W] [Fintype Ref] [DecidableEq Ref]
    {sid : Sid} {C : Finset (Fin 2)} {D : Model S Sid M} {view : X → S.Table} {act : Action S X}
    {rel : X → M → Prop} (E : S.Encoding Sid)

theorem Implements.law (proof : Implements sid C D view act rel) (Y : E.CallerProgram W α)
    (ok : E.allowed sid C Y) (x : X) (m : M) (h : rel x m) (g : GlobalState S Sid)
    (hg : ForeignEq sid (D.oracle m) g) (ρ : Device W Ref) :
    observe (E.kernel D W Ref) Y (m,ρ) =
      observe (closedHandler W) (E.compile sid view act Y x g) ρ := by
  induction Y using OracleComp.induction generalizing x m g ρ with
  | pure a =>
    change _ = observe (closedHandler W) (pure a) ρ
    simp [observe]
  | query_bind q next ih =>
    change observe _ (.liftBind q next) _ = observe _ (E.compile sid view act (.liftBind q next) x g) ρ
    have ho := OracleComp.QueriesSatisfy.liftBind_iff.mp ok
    rcases q with n | op | ⟨i | ⟨c,_|ws⟩,e⟩
    · rw [obs_draw,compile,compileWith,obs_draw]
      exact congrArg _ (funext fun a => ih a (ho.2 a) x m h g hg ρ)
    · rw [obs_step,compile,compileWith,obs_step,kernel,PMF.bind_map]
      exact congrArg _ (funext fun a => ih a.1 (ho.2 a.1) x m h g hg a.2)
    · obtain ⟨m',hm,hr,hf⟩ := proof.move i x m h
      simp only [obs_step,compile,compileWith,kernel,hm,PMF.pure_map,PMF.pure_bind]
      exact ih _ (ho.2 _) _ m' hr g (fun t ht => (hf t ht).trans (hg t ht)) ρ
    · have a := ForeignEq.response E hg
      rw [proof.table _ _ h] at a
      simp only [obs_step,compile,compileWith,kernel,PMF.bind_map]
      rw [← a]
      refine congrArg _ (funext fun y => ?_)
      exact ih () (ho.2 ()) x m h g hg y.2
    · obtain ⟨ha,hb⟩ := hg.write c ws
      obtain ⟨hr,hg'⟩ := proof.write c ws x m h ho.1
      rw [obs_step,compile,compileWith,kernel,PMF.pure_bind]
      dsimp only
      rw [ha]
      exact ih _ (ho.2 _) x _ hr _ (by rw [hg']; exact hb) ρ

end QromOT.BatchOT.Grouped.Shape.Encoding
