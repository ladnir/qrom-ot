module

public import QromOT.Grouped.SaltBound
public import QromOT.Grouped.PadGlobal

/-! # Adaptive programming of the actual packet digest -/

@[expose] public noncomputable section
namespace QromOT.BatchOT.Grouped.Shape

open Cslib Cslib.Quantum Cslib.Crypto.Protocols.UC Cslib.Crypto.Protocols.UC.Quantum
open Cslib.Crypto.Protocols.UC.Quantum.ProgrammableRO (State)
open PadSwap (Word Init)
open scoped BigOperators Classical
set_option synthInstance.maxSize 2000

variable {P : Params} (S : Shape P)
abbrev Fields := P.Offset × P.Offset × (S.G → S.H → P.RowCt) × (S.G → S.A → S.codec.Extra)
abbrev BindTable := P.Salt → S.Fields → BitVec P.wb

variable {S}
def binds (T : S.Table) : S.BindTable := fun n x => T ⟨.bind,n,x⟩

def replaceBind (T : S.Table) (B : S.BindTable) : S.Table
  | ⟨.bind,n,x⟩ => B n x
  | x => T x

theorem replace_self (T : S.Table) : replaceBind T (binds T) = T := by
  funext ⟨p,x⟩
  cases p <;> rfl

theorem replace_at (T : S.Table) (B : S.BindTable) (n : P.Salt) (x : S.Fields)
    (h : BitVec P.wb) :
    replaceBind T (SaltQuery.put B n x h) = install (replaceBind T B) (n,x) h := by
  funext ⟨p,y⟩
  by_cases e : p = .bind
  · subst p
    obtain ⟨m,y⟩ := y
    by_cases hm : m = n
    · subst m
      by_cases hy : y = x
      · subst y
        simp [replaceBind,SaltQuery.put,install]
      · simp [replaceBind,SaltQuery.put,install,hy]
    · simp [replaceBind,SaltQuery.put,install,hm]
  · rw [install_other _ _ _ e]
    cases p <;> first | rfl | contradiction

theorem fresh_bind (f : S.Table → ℝ) :
    (𝔼 T, f T) = 𝔼 T, 𝔼 B, f (replaceBind T B) := by
  let e : Equiv.Perm (S.Table × S.BindTable) :=
    (show Function.Involutive (fun p : S.Table × S.BindTable => (replaceBind p.1 p.2,binds p.1))
      from by
        intro p
        refine Prod.ext ?_ rfl
        funext ⟨d,x⟩
        cases d <;> rfl).toPerm
  have h := Fintype.expect_equiv e (fun p => f (replaceBind p.1 p.2)) (fun p => f p.1)
    (fun _ => rfl)
  simp only [QromOT.BatchOTq.expect_prod,Finset.expect_const Finset.univ_nonempty] at h
  exact h.symm

namespace Encoding
variable {Sid : Type} [DecidableEq Sid] (E : S.Encoding Sid) (sid : Sid)

def decodeBind (u : Word E.address.width) : Option S.Body :=
  match E.address.dec u with
  | some (i,⟨.bind,L⟩) => if i = sid then some L else none
  | _ => none

def encBind (n : P.Salt) (x : S.Fields) (h : BitVec P.wb) :=
  E.answer ⟨.bind,n,x⟩ h

theorem global_bind (st : State Sid S.Value) :
    st.answer E.answer E.address.dec = PadSwap.answer (E.decodeBind sid) E.encBind
      (binds (localTable sid st)) (fun u => if (E.decodeBind sid u).isSome then 0
        else st.answer E.answer E.address.dec u) := by
  funext u
  unfold PadSwap.answer decodeBind
  dsimp only
  cases e : E.address.dec u with
  | none => rfl
  | some ix =>
    obtain ⟨i,p,x⟩ := ix
    cases p <;> try rfl
    obtain ⟨n,x⟩ := x
    by_cases hi : i = sid
    · subst i; simp only [↓reduceIte]; exact State.answer_some E.answer st e
    · simp [hi]

variable {Ω W R : Type} [Fintype Ω] [Wires W] [Fintype R] [DecidableEq R]
  [Nonempty P.Salt] (T : S.Table) (s : S.Sender) (k : Ω → S.First)
  (ρ : Init W R) (pre : PadSwap.Prog E.address.width E.width W Ω)
  (post : S.Table → P.Salt → Ω → SaltQuery.Closed W Bool)

def digestPre (B : S.BindTable) := SaltQuery.initial (E.decodeBind sid) E.encBind B pre

/-- The malicious receiver chooses its actual first message at the end
of a quantum computation. The body can depend on this message. -/
theorem digest_bound {Q : ℕ}
    (cost : OracleComp.IsCostBounded (portCost (fun _ : PadSwap.Query E.address.width E.width => 1))
      pre Q) :
    |(𝔼 B, 𝔼 n, SaltQuery.score ρ (E.digestPre sid pre B >>= post (replaceBind T B) n)) -
     (𝔼 B, 𝔼 h, 𝔼 n, SaltQuery.score ρ (E.digestPre sid pre B >>= fun ω =>
       post (install (replaceBind T B)
         (body T {s with salt := n} (k ω) s.difference.val) h) n ω))| ≤
      2 * (Q * 2 / √(Fintype.card P.Salt)) := by
  have hb := SaltQuery.adaptive (E.decodeBind sid) E.encBind ρ pre
    (fun B => post (replaceBind T B))
    (fun n ω => (body T {s with salt := n} (k ω) s.difference.val).2) cost
  simp only [SaltQuery.programmed,replace_at] at hb
  exact hb

end Encoding
end QromOT.BatchOT.Grouped.Shape
