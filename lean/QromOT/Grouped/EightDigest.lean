import QromOT.Grouped.EightUnseen

/-! # Reindexing the packet digest, including runs without a first message -/
noncomputable section
namespace QromOT.BatchOT.Grouped.Eight.Suite.Encoding
open Cslib Cslib.Quantum Cslib.Crypto.Protocols.UC Cslib.Crypto.Protocols.UC.Quantum
open Cslib.Crypto.Protocols.UC.Quantum.ProgrammableRO (State)
open QromOT.BatchOT.Grouped.Eight.Protocol
set_option synthInstance.maxSize 3000
set_option maxHeartbeats 1400000
variable {S : Suite}

namespace Transcript
open Finset Cslib.Probability.PMF
open scoped Classical BigOperators
local notation "𝒰" => Cslib.Probability.PMF.uniformOfFintype


abbrev BindTable (S : Suite) := Body S.G → Digest

def binds (T : S.Book) : BindTable S := fun L => T ⟨.bind,L⟩

def replaceBind (T : S.Book) (B : BindTable S) : S.Book
  | ⟨.bind,L⟩ => B L
  | x => T x

def exchange (L : Body S.G) : Equiv.Perm (BindTable S × Digest) :=
  (show Function.Involutive (fun p : BindTable S × Digest =>
    (Function.update p.1 L p.2,p.1 L)) from by
      rintro ⟨B,h⟩
      simp [Function.update_idem]).toPerm

theorem replace_at (T : S.Book) (B : BindTable S) (L : Body S.G) (h : Digest) :
    replaceBind T (Function.update B L h) = Split.install (replaceBind T B) L h := by
  funext ⟨p,y⟩
  by_cases e : p = .bind
  · subst p
    change Function.update B L h y = _
    by_cases hy : y = L
    · subst y; simp [Split.install]
    · simp [Split.install,hy,replaceBind]
  · rw [Split.other _ _ _ e]
    cases p <;> first | rfl | contradiction

theorem fresh_bind (f : S.Book → ℝ) :
    (𝔼 T, f T) = 𝔼 T, 𝔼 B, f (replaceBind T B) := by
  let e : Equiv.Perm (S.Book × BindTable S) :=
    (show Function.Involutive (fun p : S.Book × BindTable S => (replaceBind p.1 p.2,binds p.1))
      from by
        intro p
        refine Prod.ext ?_ rfl
        funext ⟨d,x⟩
        cases d <;> rfl).toPerm
  have h := Fintype.expect_equiv e (fun p => f (replaceBind p.1 p.2)) (fun p => f p.1)
    (fun _ => rfl)
  simp only [QromOT.BatchOTq.expect_prod,Finset.expect_const Finset.univ_nonempty] at h
  exact h.symm


def raw (T : S.Book) (s : S.TapeS) (k : S.KeysMsg) :=
  body (table T) S.parity s k s.difference

def installed (T : S.Book) (h : Digest) (L : S.KeysMsg → Body S.G) :=
  fun k => Split.install T (L k) h

def ordinary (T : S.Book) (s : S.TapeS) (k : S.KeysMsg) (L : Body S.G)
    (ρ : Challenge) : S.ReplyMsg × Late S :=
  let b := base (table T) S.parity s k
  let δ := s.difference + (table T).tweak ρ
  ((L,fun j v => (table T).tag s.η ρ j v (lam S.π δ v (mix ((table T).checks ρ j) b))),
    payloadAt T s (b,δ))

def normal (T : S.Book) (s : S.TapeS) (h : Digest) (L : S.KeysMsg → Body S.G) :
    Strategy S where
  first k := (ordinary T s k (L k) (Split.preview T k h)).1
  last k := (ordinary T s k (L k) (Split.preview T k h)).2

def blank (T : S.Book) (B : BindTable S) (n : Nonce) :=
  replaceBind T (fun L => if L.ξ = n then 0 else B L)

def slice (S : Suite) (n : Nonce) : Set S.Address :=
  {z | ∃ L : Body S.G, L.ξ = n ∧ z = ⟨.bind,L⟩}

theorem unique_slice (S : Suite) : Pairwise (Function.onFun Disjoint (slice S)) := by
  intro a b hab
  apply Set.disjoint_left.mpr
  rintro z ⟨x,rfl,rfl⟩ ⟨y,rfl,he⟩
  exact hab (congrArg Body.ξ (eq_of_heq (Sigma.mk.inj he).2))

theorem off_slice (T : S.Book) (B : BindTable S) (n : Nonce)
    (z : S.Address) (hz : z ∉ slice S n) : blank T B n z = replaceBind T B z := by
  rcases z with ⟨p,z⟩
  cases p with
  | bind =>
    have he : z.ξ ≠ n := fun e => hz ⟨z,e,rfl⟩
    simp only [blank,replaceBind,ite_eq_right he]
  | _ => simp only [blank,replaceBind]

variable {Sid W Ref : Type} [DecidableEq Sid] [Wires W] [Fintype Ref] [DecidableEq Ref]
    (sid : Sid) (E : S.Encoding Sid) (Y : E.CallerProgram W Bool) (ρ : Device W Ref)
    (g : GlobalState S Sid)

def setupScore (T : S.Book) (s : S.TapeS) (h : Digest) (L : S.KeysMsg → Body S.G) :=
  score sid E Y ρ g (switch T (installed T h L)) (normal T s h L)

theorem bind_swap (T : S.Book) (s : S.TapeS) :
    (𝔼 B, score sid E Y ρ g (switch (blank T B s.ξ) (fun _ => replaceBind T B))
      (actual (replaceBind T B) s)) =
    (𝔼 B, 𝔼 h, score sid E Y ρ g (switch (blank T B s.ξ) (installed (replaceBind T B) h (raw T s)))
      (normal T s h (raw T s))) := by
  simp only [score_sum sid E Y ρ g keyOf,expect_sum_comm]
  refine sum_congr rfl fun j _ => ?_
  cases j with
  | none =>
    refine expect_congr rfl fun B _ => ?_
    rw [← expect_const (s := (univ : Finset (Digest))) univ_nonempty
      (part sid E Y ρ g keyOf none _ _)]
    exact expect_congr rfl fun h _ => switch_eq sid E Y ρ g (by simp)
  | some k =>
    let x := raw T s k
    let φ (B : BindTable S) := part sid E Y ρ g keyOf (some k)
      (switch (blank T B s.ξ) (fun _ => replaceBind T B)) (actual (replaceBind T B) s)
    let ψ (B : BindTable S) (h : Digest) := part sid E Y ρ g keyOf (some k)
      (switch (blank T B s.ξ) (installed (replaceBind T B) h (raw T s))) (normal T s h (raw T s))
    have he := Fintype.expect_equiv (exchange (S := S) x)
      (fun p => ψ p.1 p.2) (fun p => φ p.1) (by
        rintro ⟨B,h⟩
        change ψ B h = φ (Function.update B x h)
        have same : blank T (Function.update B x h) s.ξ = blank T B s.ξ := by
          unfold blank
          apply congrArg (replaceBind T)
          funext L
          by_cases e : L = x
          · subst L; simp [x,raw,body]
          · simp [e]
        unfold φ ψ
        rw [same]
        apply switch_eq
        rintro k' hk
        obtain rfl : k' = k := Option.some.inj hk
        refine ⟨(replace_at T B x h).symm,?_⟩
        let U := replaceBind T (Function.update B x h)
        have d : rho (table U) k' (raw U s k') = Split.preview T k' h := by
          change rho (table (replaceBind T (Function.update B x h))) k' x = _
          rw [replace_at]
          exact Split.challenge (replaceBind T B) k' h x
        change _ = (ordinary U s k' x (rho (table U) k' (raw U s k'))).1 ∧
          _ = (ordinary U s k' x (rho (table U) k' (raw U s k'))).2
        rw [d]
        exact ⟨rfl,rfl⟩)
    simp only [QromOT.BatchOTq.expect_prod,expect_const univ_nonempty] at he
    exact he.symm

theorem avg_le {N : Type} [Fintype N] [Nonempty N] {u v : N → ℝ} {d : ℝ}
    (h : ∀ n, |u n - v n| ≤ d) : |(𝔼 n, u n) - (𝔼 n, v n)| ≤ d := by
  rw [← expect_sub_distrib]
  exact (abs_expect_le _ _).trans (expect_le univ_nonempty fun n _ => h n)

variable {Sid W Ref : Type} [DecidableEq Sid] [Wires W] [Fintype Ref] [DecidableEq Ref]
    (sid : Sid) (E : S.Encoding Sid) (Y : E.CallerProgram W Bool) (ρ : Device W Ref)
    (g : GlobalState S Sid)

variable (s : S.TapeS) {Q : ℕ}
  (hq : OracleComp.IsCostBounded (E.count W) Y Q)

def initialScore (T : S.Book) :=
  𝔼 n, score sid E Y ρ g (fun _ => T) (actual T {s with ξ := n})

def programmedScore (T : S.Book) :=
  𝔼 h, 𝔼 n, setupScore sid E Y ρ g T {s with ξ := n} h (raw T {s with ξ := n})

include hq in
theorem local_digest (T : S.Book) :
    |(𝔼 B, initialScore sid E Y ρ g s (replaceBind T B)) -
     (𝔼 B, programmedScore sid E Y ρ g s (replaceBind T B))| ≤
       2 * (Q * 2 / √(Fintype.card Nonce)) := by
  let m := 𝔼 B, 𝔼 n, score sid E Y ρ g (switch (blank T B n) (fun _ => replaceBind T B))
    (actual (replaceBind T B) {s with ξ := n})
  rw [two_mul]
  refine (abs_sub_le _ m _).trans (add_le_add ?_ ?_)
  · rw [abs_sub_comm]
    refine avg_le fun B => ?_
    unfold initialScore
    rw [constant]
    exact key_loss sid E Y ρ g hq (fun n => actual (replaceBind T B) {s with ξ := n})
      (blank T B) (replaceBind T B) (fun _ _ => replaceBind T B)
      (slice S) (unique_slice S) (off_slice T B)
  · have hm : m = 𝔼 B, 𝔼 h, 𝔼 n, score sid E Y ρ g
        (switch (blank T B n) (installed (replaceBind T B) h (raw T {s with ξ := n})))
        (normal T {s with ξ := n} h (raw T {s with ξ := n})) := by
      unfold m
      rw [expect_comm]
      refine Eq.trans (expect_congr rfl fun n _ => bind_swap sid E Y ρ g T {s with ξ := n}) ?_
      rw [expect_comm]
      exact expect_congr rfl fun _ _ => expect_comm ..
    rw [hm]
    refine avg_le fun B => avg_le fun h => ?_
    exact key_loss sid E Y ρ g hq (fun n => normal T {s with ξ := n} h (raw T {s with ξ := n}))
      (blank T B) (replaceBind T B)
      (fun n => installed (replaceBind T B) h (raw T {s with ξ := n}))
      (slice S) (unique_slice S) (off_slice T B)

include hq in
theorem digest :
    |(𝔼 T, initialScore sid E Y ρ g s T) -
      (𝔼 T, programmedScore sid E Y ρ g s T)| ≤ 2 * (Q * 2 / √(Fintype.card Nonce)) := by
  rw [fresh_bind (initialScore sid E Y ρ g s),fresh_bind (programmedScore sid E Y ρ g s)]
  exact avg_le (local_digest sid E Y ρ g s hq)

end Transcript
end QromOT.BatchOT.Grouped.Eight.Suite.Encoding
