import QromOT.Global.Oracle.AuthNativeReceiver
import QromOT.Global.Authenticated.Honest.Replay
import QromOT.Global.Authenticated.Receiver.ReplayNative

/-! # Replay coupling for the authenticated corrupt-receiver simulator

The proof retains the initial target table as ghost state. At each activation
we join it to the current foreign slices. Outside programming can change those
slices arbitrarily, without changing the invariant at the target.
-/

noncomputable section
set_option backward.isDefEq.respectTransparency false
namespace QromOT.BatchOT.Global.AuthNativeReceiver

open Cslib Cslib.Quantum Cslib.Crypto.Protocols.UC Cslib.Crypto.Protocols.UC.Quantum
open QromOT.BatchOTq Compact AuthenticatedLayout AuthReceiverReplay
open AuthReceiverReplayCaller AuthReceiverReplayLegacy AuthReceiverReplayMatch
open ReceiverIdealSteps (setupOf valid)
open AuthenticatedIdealPrefix (core)
variable {P : Params} {Sid W Ref : Type} [Session Sid] [DecidableEq Sid]
variable [Nonempty P.Table] [Nonempty P.Seed] [Nonempty P.Offset]
  [Nonempty P.Salt] [Nonempty P.OutSalt]

private def base (sid : Sid) (s : OldIdealState P Sid) (g : Bank P Sid) :=
  Function.update (unpack g.lookup) sid (s.2 sid)

omit [Session Sid] [Nonempty P.Table] [Nonempty P.Seed] [Nonempty P.Offset]
  [Nonempty P.Salt] [Nonempty P.OutSalt] in
private theorem base_eq (sid : Sid) (s : OldIdealState P Sid) (g : Bank P Sid)
    (hv : ok sid (s,g)) :
    g.lookup = readTables (setupOf (base sid s g) sid s.1.1.core).tables := by
  rw [← read_unpack g.lookup]
  apply congrArg readTables
  funext i
  by_cases hi : i = sid
  · subst i
    rw [hv.2]
    simp [base,setupOf]
  · simp [base,setupOf,Function.update_of_ne hi]

private theorem successor (sid : Sid) (encS : ProbComp P.EncCoins)
    (j : Command P) (s : OldIdealState P Sid) (g : Bank P Sid)
    (r : LocalR P j) (t : OldIdealState P Sid) (hv : ok sid (s,g))
    (hr : (r,t) ∈ (liftStep (idealStep sid encS) j s).support) :
    valid t.1 ∧ t.2 = s.2 ∧
      (advance sid j s g t).lookup = readTables (setupOf (base sid s g) sid t.1.1.core).tables := by
  have he := base_eq sid s g hv
  rcases s with ⟨⟨m,ot⟩,T⟩
  rcases j with ⟨i,x⟩ | ⟨i,x⟩ | q
  · rw [liftStep,idealStep,PMF.mem_support_pure_iff] at hr
    cases hr
    exact ⟨hv.1,rfl,he⟩
  · rw [liftStep,PMF.mem_support_pure_iff] at hr
    cases hr
    exact ⟨hv.1,rfl,he⟩
  · rw [liftStep,idealStep,PMF.map_comp] at hr
    obtain ⟨⟨v,u⟩,hu,h⟩ := (PMF.mem_support_map_iff ..).mp hr
    cases h
    refine ⟨ReceiverIdealSteps.schedule_valid encS (T sid) (m,ot) q hv.1 (v,u) hu,rfl,?_⟩
    exact lookup_update sid encS _ g _ q hv.1 he v u (by simpa [base] using hu)

theorem keep (sid : Sid) (encS : ProbComp P.EncCoins)
    (j : Command P) (st : OldIdealState P Sid × Bank P Sid) (r : LocalR P j)
    (st' : OldIdealState P Sid × Bank P Sid)
    (hv : ok sid st) (hr : (r,st') ∈ (kernel sid encS j st).support) :
    ok sid st' := by
  rcases st with ⟨s,g⟩
  unfold kernel at hr
  obtain ⟨⟨v,t⟩,hu,h⟩ := (PMF.mem_support_map_iff ..).mp hr
  cases h
  obtain ⟨valid',ht,he⟩ := successor sid encS j s g r t hv hu
  refine ⟨valid',?_⟩
  change unpack (advance sid j s g t).lookup sid = (setupOf t.2 sid t.1.1.core).tables sid
  rw [he,unpack_read,ht]
  simp [base,setupOf]

variable [Wires W] [Fintype Ref] [DecidableEq Ref]

theorem law (sid : Sid) (encS : ProbComp P.EncCoins) (k : ℕ) :
    ClassicalLaw (W := W) (Ref := Ref) (L := LocalL P k) (R := LocalR P)
      (core sid encS k) repr (kernel sid encS) (ok sid) := by
  intro j e s g ρ hv
  have hb := base_eq sid s g hv
  rcases s with ⟨⟨m,ot⟩,T⟩
  rcases j with ⟨i,x⟩ | ⟨i,x⟩ | q
  · have h := AuthenticatedIdealPrefix.handle_party sid encS k i x ((m,ot),g)
    simp only [kernel,liftStep,idealStep,PMF.pure_map,placeState,repr,advance]
    apply ReceiverIdealExecution.closedParty
    rw [h]
    unfold ReceiverIdeal.partyStep
    split <;> rfl
  · simp only [kernel,liftStep,PMF.pure_map,placeState,repr,advance]
    apply ReceiverIdealExecution.closedParty
    exact AuthenticatedIdealPrefix.handle_routed_input sid encS k i x ((m,ot),g)
  · have h := closedSchedule sid encS k q e (m,ot) _ g ρ hv.1 hb
    simp only [base, Function.update_self] at h
    simp only [kernel,liftStep,idealStep,PMF.map_comp]
    exact h

/-- One sampling of the original controller suffices for both executions.
The state invariant needs the initial table only on the target slice. -/
def coupling (sid : Sid) (encS : ProbComp P.EncCoins) :
    ClassicalCoupling sid (idealBank sid) (liftStep (idealStep sid encS)) (kernel sid encS)
      (fun s t => s = t ∧ valid s.1) where
  joint j s _ g := (liftStep (idealStep sid encS) j s).map
    fun (r,t) => (r,t,t,advance sid j s g t)
  old := by
    intro j s u g d hI ha
    rw [PMF.map_comp]
    exact PMF.map_id _
  native := by
    intro j s u g d hI ha
    obtain ⟨rfl,_⟩ := hI
    rw [PMF.map_comp]
    rfl
  preserve := by
    intro j s u g d hI ha r s' u' g' hr
    obtain ⟨rfl,hv⟩ := hI
    have ho : ok sid (s,g) := by
      refine ⟨hv,?_⟩
      rw [← AuthenticatedReal.agrees_targetTable sid d (idealBank sid s) g ha]
      change unpack (readTables _) sid = _
      rw [unpack_read]
    obtain ⟨⟨v,t⟩,hu,h⟩ := (PMF.mem_support_map_iff ..).mp hr
    have hsucc := successor sid encS j s g v t ho hu
    simp only [Prod.mk.injEq] at h
    obtain ⟨h₁,h₂,h₃,h₄⟩ := h
    subst r s' u' g'
    obtain ⟨valid',ht,he⟩ := hsucc
    refine ⟨⟨rfl,valid'⟩, ?_, ?_, ?_⟩
    · intro i x hi
      change readTables (setupOf t.2 sid t.1.1.core).tables (i,x) =
        readTables (setupOf s.2 sid s.1.1.core).tables (i,x)
      rcases x with ⟨p,x⟩
      cases p <;> simp [ht,readTables,setupOf,Function.update_of_ne hi]
    · intro i x hi
      rw [he,base_eq sid s g ho]
      rcases x with ⟨p,x⟩
      cases p <;> simp [readTables,setupOf,Function.update_of_ne hi]
    · intro x
      rw [he]
      change readTables (setupOf t.2 sid t.1.1.core).tables (sid,x) = _
      rcases x with ⟨p,x⟩
      cases p <;> simp [ht,readTables,setupOf,base]

end QromOT.BatchOT.Global.AuthNativeReceiver
