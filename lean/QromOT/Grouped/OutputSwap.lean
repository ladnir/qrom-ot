import QromOT.Grouped.OutputClock

/-! # Reindexing output cells at the correction actually used by the sender -/
noncomputable section
namespace QromOT.BatchOT.Grouped.Shape.Encoding
open Cslib Cslib.Quantum Cslib.Crypto.Protocols.UC Cslib.Crypto.Protocols.UC.Quantum
open Cslib.Crypto.Protocols.UC.Quantum.ProgrammableRO (State)
open QromOT.BatchOTq
set_option synthInstance.maxSize 2400
set_option maxHeartbeats 360000
variable {P : Params} {S : Shape P}

namespace Transcript
open Finset Cslib.Probability.PMF
open scoped Classical BigOperators
local notation "𝒰" => Cslib.Probability.PMF.uniformOfFintype
open QromOT.BatchOTq.Receiver.Rows
open Hidden (Odd Masks Noise)


variable (T : S.Table) (s : S.Sender) (h : BitVec P.wb) (δ : Odd P)
    (M : P.Pairs) (u : Correction P) (p : Hidden.Masks P)

def putOut := (Hidden.outputs s δ u).write T (Hidden.padValue s u M p)

theorem put_miss {d : Purpose} (hd : d ≠ .output) (a : S.Input d) :
    putOut T s δ M u p ⟨d,a⟩ = T ⟨d,a⟩ :=
  Slice.miss _ _ _ fun _ he => hd (congrArg Sigma.fst he.symm)

theorem zero_put :
    zeroOut (putOut T s δ M u p) s.finalSalt = zeroOut T s.finalSalt := by
  funext ⟨d,x⟩
  by_cases he : d = .output
  · subst d
    obtain ⟨n,j,v,z⟩ := x
    by_cases hn : n = s.finalSalt
    · subst n; simp [zeroOut]
    simp only [zeroOut,hn,↓reduceIte]
    exact Slice.miss _ _ _ fun i e => hn (congrArg Prod.fst (eq_of_heq (Sigma.mk.inj e.symm).2))
  · have e := put_miss T s δ M u p he x
    cases d <;> first | exact e | contradiction

theorem first_put :
    (literal (putOut T s δ M u p) s h δ).first = (literal T s h δ).first := by
  have he : CoreSame T (putOut T s δ M u p) := fun _ _ hd => put_miss T s δ M u p hd
  funext k
  have hc : checks (putOut T s δ M u p) = checks T := by
    funext c
    unfold checks
    rw [put_miss T s δ M u p (d := .check) (by decide)]
  simp only [literal,same_body T s h he,same_preview T h he]
  refine Prod.ext rfl ?_
  funext j v
  simp only [tags,tag,
    put_miss T s δ M u p (d := .tag) (by decide)]
  rw [hc]

variable {Sid W Ref : Type} [DecidableEq Sid] [Wires W] [Fintype Ref] [DecidableEq Ref]
    (sid : Sid) (E : S.Encoding Sid) (Y : E.CallerProgram W Bool) (ρ : Device W Ref)
    (g : GlobalState S Sid)


theorem swap_at :
    let U := putOut T s δ M u p
    part sid E Y ρ g lastOf (some (M,u)) (outputView U s h δ true none)
      (outputStrategy U s h δ none) =
    part sid E Y ρ g lastOf (some (M,u)) (outputView T s h δ true (some p))
      (outputStrategy T s h δ (some p)) := by
  dsimp only
  apply part_eq sid E Y ρ g lastOf (fun _ _ hp => hp.last)
  · intro x hx
    unfold outputView outputTable
    rcases hx with hx|hx
    · rw [hx]
      simp only [↓reduceIte,zero_put]
    · rw [hx]
      rfl
  · rintro ⟨a,v⟩ hx
    cases a with
    | initial => rfl
    | replied => simp only [outbox,outputStrategy,first_put]
    | finished k m w =>
      have he : some (m,w) = some (M,u) := hx.resolve_left (by simp [lastOf])
      obtain ⟨rfl,rfl⟩ := Prod.mk.inj (Option.some.inj he)
      exact congrArg (fun y => some (Message.payload (S := S) y)) (Hidden.agrees T s δ w m p)

end Transcript
end QromOT.BatchOT.Grouped.Shape.Encoding
