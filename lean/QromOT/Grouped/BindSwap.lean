import QromOT.Grouped.Clock
import QromOT.Grouped.Digest

/-! # Reindexing the packet digest, including runs without a first message -/
noncomputable section
namespace QromOT.BatchOT.Grouped.Shape.Encoding
open Cslib Cslib.Quantum Cslib.Crypto.Protocols.UC Cslib.Crypto.Protocols.UC.Quantum
open Cslib.Crypto.Protocols.UC.Quantum.ProgrammableRO (State)
open QromOT.BatchOTq
set_option synthInstance.maxSize 2400
set_option maxHeartbeats 900000
variable {P : Params} {S : Shape P}

namespace Transcript
open Finset Cslib.Probability.PMF
open scoped Classical BigOperators
local notation "𝒰" => Cslib.Probability.PMF.uniformOfFintype

def normal (T : S.Table) (s : S.Sender) (h : BitVec P.wb)
    (L : S.First → S.Body) : Strategy S where
  first k := (L k,tags T s (preview T k h) (s.difference.val + gamma T (preview T k h)))
  last k M := send T s M (s.difference.val + gamma T (preview T k h))

def raw (T : S.Table) (s : S.Sender) := fun k => body T s k s.difference.val

def installed (T : S.Table) (h : BitVec P.wb) (L : S.First → S.Body) :=
  fun k => install T (L k) h

def blank (T : S.Table) (B : S.BindTable) (n : P.Salt) :=
  replaceBind T (Function.update B n (fun _ => 0))

def slice (S : Shape P) (n : P.Salt) : Set S.Address :=
  { z | ∃ y : S.Fields, z = ⟨.bind,n,y⟩ }

theorem unique_slice (S : Shape P) : Pairwise (Function.onFun Disjoint (slice S)) := by
  intro a b hab
  apply Set.disjoint_left.mpr
  rintro z ⟨x,rfl⟩ ⟨y,he⟩
  exact hab (congrArg Prod.fst (eq_of_heq (Sigma.mk.inj he).2))

theorem off_slice (T : S.Table) (B : S.BindTable) (n : P.Salt)
    (z : S.Address) (hz : z ∉ slice S n) : blank T B n z = replaceBind T B z := by
  rcases z with ⟨p,z⟩
  cases p <;> try rfl
  obtain ⟨m,y⟩ := z
  have hm : m ≠ n := by
    rintro rfl
    exact hz ⟨_,rfl⟩
  simp [blank,replaceBind,hm]

variable {Sid W Ref : Type} [DecidableEq Sid] [Wires W] [Fintype Ref] [DecidableEq Ref]
    (sid : Sid) (E : S.Encoding Sid) (Y : E.CallerProgram W Bool) (ρ : Device W Ref)
    (g : GlobalState S Sid)

def setupScore (T : S.Table) (s : S.Sender) (h : BitVec P.wb) (L : S.First → S.Body) :=
  score sid E Y ρ g (switch T (installed T h L)) (normal T s h L)

theorem bind_swap (T : S.Table) (s : S.Sender) :
    (𝔼 B, score sid E Y ρ g (switch (blank T B s.salt) (fun _ => replaceBind T B))
      (actual (replaceBind T B) s)) =
    (𝔼 B, 𝔼 h, score sid E Y ρ g (switch (blank T B s.salt) (installed (replaceBind T B) h (raw T s)))
      (normal T s h (raw T s))) := by
  simp only [score_sum sid E Y ρ g keyOf,expect_sum_comm]
  refine sum_congr rfl fun j _ => ?_
  cases j with
  | none =>
    refine expect_congr rfl fun B _ => ?_
    rw [← expect_const (s := (univ : Finset (BitVec P.wb))) univ_nonempty
      (part sid E Y ρ g keyOf none _ _)]
    exact expect_congr rfl fun h _ => switch_eq sid E Y ρ g (by simp)
  | some k =>
    let x := (raw T s k).2
    let φ (B : S.BindTable) := part sid E Y ρ g keyOf (some k)
      (switch (blank T B s.salt) (fun _ => replaceBind T B)) (actual (replaceBind T B) s)
    let ψ (B : S.BindTable) (h : BitVec P.wb) := part sid E Y ρ g keyOf (some k)
      (switch (blank T B s.salt) (installed (replaceBind T B) h (raw T s))) (normal T s h (raw T s))
    have he := Fintype.expect_equiv (SaltQuery.exchange (Y := BitVec P.wb) s.salt x)
      (fun p => ψ p.1 p.2) (fun p => φ p.1) (by
        rintro ⟨B,h⟩
        change ψ B h = φ (SaltQuery.put B s.salt x h)
        have same : blank T (SaltQuery.put B s.salt x h) s.salt = blank T B s.salt := by
          simp only [blank,SaltQuery.put,Function.update_idem]
        unfold φ ψ
        rw [same]
        apply switch_eq
        rintro k' hk
        obtain rfl : k' = k := Option.some.inj hk
        refine ⟨(replace_at T B s.salt x h).symm,?_⟩
        let U := replaceBind T (SaltQuery.put B s.salt x h)
        have d : hash U k' (raw U s k') = preview T k' h := by
          change hash (replaceBind T _) k' (raw T s k') = _
          rw [replace_at]
          exact programmed_challenge (replaceBind T B) (raw T s k') h k'
        change _ = (raw U s k', tags U s (hash U k' (raw U s k'))
          (s.difference.val + gamma U (hash U k' (raw U s k')))) ∧
          _ = fun M => send U s M (s.difference.val + gamma U (hash U k' (raw U s k')))
        rw [d]
        exact ⟨rfl,rfl⟩)
    simp only [QromOT.BatchOTq.expect_prod,expect_const univ_nonempty] at he
    exact he.symm

end Transcript
end QromOT.BatchOT.Grouped.Shape.Encoding
