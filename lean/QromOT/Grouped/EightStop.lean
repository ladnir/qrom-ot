import QromOT.Grouped.EightMaskLift

/-! # Stopping before the first response, including the residual query budget -/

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
open LateSlots
namespace Stop

variable {Sid W Ref : Type} [DecidableEq Sid] (E : S.Encoding Sid) (sid : Sid)
    (T : S.Book) (anchor : Strategy S)

/-- A first packet has reached the sender, but its reply is still undetermined. -/
structure Pending (W : Type) where
  log : Log S
  key : S.KeysMsg
  eq : keyOf log = some key
  state : GlobalState S Sid
  next : Strategy S → E.CallerProgram W Bool
  depends : ∀ f f', f.first key = f'.first key → f.last key = f'.last key → next f = next f'

theorem out_eq (k : S.KeysMsg) (f f' : Strategy S)
    (a : f.first k = f'.first k) (b : f.last k = f'.last k)
    (x : Log S) (h : keyOf x = some k) : outbox f x.stage = outbox f' x.stage := by
  rcases x with ⟨_|_|_,_⟩
  · cases h
  · simp only [keyOf,Option.some.injEq] at h
    subst k
    simp [outbox,a]
  · simp only [keyOf,Option.some.injEq] at h
    subst k
    simp [outbox,b]

abbrev Exit (W : Type) := Bool ⊕ Pending E W

def suspend : E.Route W (Log S) Bool (Exit E W) := fun i next x g =>
  let y := action anchor i x
  if h : keyOf y.2 = none then .inl y
  else .inr (.inr ⟨y.2,_,(Option.some_get (Option.isSome_iff_ne_none.mpr h)).symm,g,
    fun f => next (action f i x).1, by
      intro f f' a b
      have eq : action f i x = action f' i x := by
        apply step_eq
        rw [step_state f anchor i x]
        exact out_eq _ _ _ a b _ (Option.some_get (Option.isSome_iff_ne_none.mpr h)).symm
      rw [eq]⟩)

def cut (Y : E.CallerProgram W Bool) :=
  E.compileWith sid (fun _ => T) (suspend E anchor) Sum.inl Y

variable (V : S.KeysMsg → S.Book) (f : Strategy S)

def resume : Exit E W → ProbOracleComp (ClosedPorts W) Bool
  | .inl a => pure a
  | .inr p => E.compile sid (switch T V) (action f) (p.next f) p.log p.state

theorem splice (Y : E.CallerProgram W Bool) (x : Log S) (g : GlobalState S Sid)
    (hx : keyOf x = none) :
    E.compile sid (switch T V) (action f) Y x g =
      (cut E sid T anchor Y x g >>= resume E sid T V f) := by
  unfold compile cut
  induction Y using OracleComp.induction generalizing x g with
  | pure => rfl
  | query_bind q next ih =>
    change E.compileWith _ _ _ _ (.liftBind q next) _ _ =
      (E.compileWith _ _ _ _ (.liftBind q next) _ _ >>= _)
    rcases q with n|op|⟨i|⟨c,_|ws⟩,e⟩ <;> rw [compileWith,compileWith]
    · exact congrArg (PFunctor.FreeM.liftBind _) (funext fun a => ih a _ _ hx)
    · exact congrArg (PFunctor.FreeM.liftBind _) (funext fun a => ih a _ _ hx)
    · dsimp only [suspend]
      by_cases h : keyOf (action anchor i x).2 = none
      · rw [dite_eq_left h]
        have same : action anchor i x = action f i x := by
          apply step_eq
          revert h
          generalize (action anchor i x).2 = y
          rcases y with ⟨_|_|_,_⟩ <;> simp [keyOf,outbox]
        rw [← same]
        exact ih _ _ _ h
      · rw [dite_eq_right h]
        rw [step_state f anchor i x]
        rfl
    · have a : switch T V x = T := by
        rcases x with ⟨_|_|_,_⟩ <;> first | rfl | cases hx
      rw [a]
      exact congrArg (PFunctor.FreeM.liftBind _) (funext fun _ => ih () _ _ hx)
    · exact ih _ _ _ hx

def Bounded (Q : ℕ) : Exit E W → Prop
  | .inl _ => True
  | .inr p => ∀ a, OracleComp.IsCostBounded (E.count W) (p.next a) Q

variable [Wires W] [Fintype Ref] [DecidableEq Ref]

def law (Y : E.CallerProgram W Bool) (x : Log S) (g : GlobalState S Sid) (ρ : Device W Ref) :=
  ProbOracleComp.runWith (closedHandler W) (cut E sid T anchor Y x g) ρ

private theorem support_step {α : Type} (q : _) (next : probOracleSpec (ClosedPorts W) q →
    ProbOracleComp (ClosedPorts W) α) (ρ : Device W Ref) (P : α → Prop)
    (h : ∀ a (σ : Device W Ref), ∀ u ∈ (ProbOracleComp.runWith (closedHandler W) (next a) σ).support,
      P u.1) :
    ∀ u ∈ (ProbOracleComp.runWith (closedHandler W) (.liftBind q next) ρ).support, P u.1 := by
  let d := OracleComp.sumHandler (m := fun α => Device W Ref → PMF (α × Device W Ref))
    (fun n (σ : Device W Ref) => (ProbComp.unifOracle n).map (·,σ)) (closedHandler W)
  change ∀ u ∈ ((d q ρ).bind fun a =>
    ProbOracleComp.runWith (closedHandler W) (next a.1) a.2).support, P u.1
  rw [PMF.support_bind]
  intro u hu
  obtain ⟨a,ha⟩ := Set.mem_iUnion.mp hu
  obtain ⟨_,h'⟩ := Set.mem_iUnion.mp ha
  exact h a.1 a.2 u h'

theorem residual (Y : E.CallerProgram W Bool) {Q : ℕ}
    (hq : OracleComp.IsCostBounded (E.count W) Y Q) (x : Log S) (g : GlobalState S Sid)
    (ρ : Device W Ref) : ∀ u ∈ (law E sid T anchor Y x g ρ).support, Bounded E Q u.1 := by
  unfold law cut
  induction Y using OracleComp.induction generalizing x g ρ with
  | pure a =>
    change ∀ u ∈ (PMF.pure (Sum.inl a,ρ) : PMF (Exit E W × Device W Ref)).support, Bounded E Q u.1
    simp only [PMF.support_pure,Set.mem_singleton_iff]
    rintro _ rfl
    trivial
  | query_bind q next ih =>
    change OracleComp.IsCostBounded _ (.liftBind q next : E.CallerProgram W Bool) _ at hq
    obtain ⟨_,hc⟩ := OracleComp.IsCostBounded.liftBind_iff.mp hq
    have go (a) := ih a ((hc a).mono (Nat.sub_le _ _))
    change ∀ u ∈ (ProbOracleComp.runWith _ (E.compileWith _ _ _ _ (.liftBind q next) _ _) _).support, _
    rcases q with n|op|⟨i|⟨c,_|ws⟩,e⟩ <;> rw [compileWith]
    · apply support_step
      exact fun a σ => go _ x g σ
    · apply support_step
      exact fun a σ => go _ x g σ
    · dsimp only [suspend]
      by_cases h : keyOf (action anchor i x).2 = none
      · rw [dite_eq_left h]; exact go _ _ _ _
      · rw [dite_eq_right h]
        simp only [ProbOracleComp.runWith_pure, PMF.support_pure, Set.mem_singleton_iff]
        rintro _ rfl a
        exact (hc _).mono (Nat.sub_le _ _)
    · apply support_step
      exact fun a σ => go _ x g σ
    · exact go _ _ _ _
end Stop

end QromOT.BatchOT.Grouped.Eight.Suite.Encoding.Transcript.MaskGame
