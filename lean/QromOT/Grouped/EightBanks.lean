import QromOT.Grouped.EightTransitions
import QromOT.Grouped.Slice

/-! # Separating the random tag and output tables -/

noncomputable section
namespace QromOT.BatchOT.Grouped.Eight.Suite.Encoding.Transcript.LateSlots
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

abbrev Tags (S : Suite) := S.Input .tag → Bit
abbrev Outputs (S : Suite) := S.Input .output → Msg
abbrev Odd (S : Suite) := {d : Seed // S.π d = 1}
instance oddNonempty : Nonempty (Odd S) := ⟨S.one,S.odd⟩

variable (T : S.Book) (U : Tags S) (V : Outputs S) (t : Split.Local S) (k : S.KeysMsg)

def overlay : S.Book
  | ⟨.tag,x⟩ => U x
  | ⟨.output,x⟩ => V x
  | a => T a

theorem redraw (f : S.Book → ℝ) :
    (𝔼 T, f T) = 𝔼 T, 𝔼 U, 𝔼 V, f (overlay T U V) := by
  let e : Equiv.Perm (S.Book × Tags S × Outputs S) :=
    (show Function.Involutive (fun p : S.Book × Tags S × Outputs S =>
      (overlay p.1 p.2.1 p.2.2,fun x => p.1 ⟨.tag,x⟩,fun x => p.1 ⟨.output,x⟩)) by
      intro p
      refine Prod.ext ?_ rfl
      funext ⟨d,x⟩
      cases d <;> rfl).toPerm
  have h := Fintype.expect_equiv e (fun p => f (overlay p.1 p.2.1 p.2.2)) (fun p => f p.1)
    (fun _ => rfl)
  simp only [QromOT.BatchOTq.expect_prod,expect_const univ_nonempty] at h
  exact h.symm

def b := base (table T) S.parity t.s k
def c := Split.preview T k t.h
def δ (d : Odd S) := d.val + (table T).tweak (c T t k)
def z (j : S.J) := mix ((table T).checks (c T t k) j) (b T t k)
def y (u : Correction S.n) (j : Fin S.n) := mix (S.B u.1 j) (b T t k)

def msg (j : S.J) : Bit := S.π (z T t k j)
def choice (u : Correction S.n) (j : Fin S.n) := u.2 j + S.π (y T t k u j)

variable (d : Odd S)

def tagCell (j : S.J) : S.Input .tag :=
  (t.s.η,c T t k,j,msg T t k j + 1,z T t k j + δ T t k d)

def outCell (u : Correction S.n) (j : Fin S.n) : S.Input .output :=
  (t.s.ζ,j,S.π (y T t k u j) + 1,y T t k u j + δ T t k d)

def tagSlice : Grouped.Slice (fun _ : S.Input .tag => Bit) S.J Bit where
  cell := ⟨tagCell T t k d,by intro i j h; exact congrArg (fun x => x.2.2.1) h⟩
  code _ := Equiv.refl _

def outSlice (u : Correction S.n) : Grouped.Slice (fun _ : S.Input .output => Msg) (Fin S.n) Msg where
  cell := ⟨outCell T t k d u,by intro i j h; exact congrArg (fun x => x.2.1) h⟩
  code _ := Equiv.refl _

def putTag := (tagSlice T t k d).write U t.noise

def putOut (M : S.InputPairs) (u : Correction S.n) :=
  (outSlice T t k d u).write V (fun j => t.pads j + M j (choice T t k u j + 1))

theorem tag_kept (j : S.J) :
    let a := (t.s.η,c T t k,j,msg T t k j,z T t k j)
    putTag T U t k d a = U a := by
  apply Slice.miss
  intro i e
  have e₁ : i = j := congrArg (fun x => x.2.2.1) e
  subst i
  have h : msg T t k j + 1 = msg T t k j := congrArg (fun x => x.2.2.2.1) e
  exact QromOT.BatchOTq.zmod2_succ_ne _ h

theorem out_kept (M : S.InputPairs) (u : Correction S.n) (j : Fin S.n) :
    let a := (t.s.ζ,j,S.π (y T t k u j),y T t k u j)
    putOut T V t k d M u a = V a := by
  apply Slice.miss
  intro i e
  have e₁ : i = j := congrArg (fun x => x.2.1) e
  subst i
  have h : S.π (y T t k u j) + 1 = S.π (y T t k u j) := congrArg (fun x => x.2.2.1) e
  exact QromOT.BatchOTq.zmod2_succ_ne _ h

theorem tagChange (a : S.Input .tag) (ha : putTag T U t k d a ≠ U a) :
    ∃ i, tagCell T t k d i = a := by
  by_contra h
  exact ha ((tagSlice T t k d).miss U t.noise (x := a) (not_exists.mp h))

theorem outChange (M : S.InputPairs) (u : Correction S.n) (a : S.Input .output)
    (ha : putOut T V t k d M u a ≠ V a) : ∃ i, outCell T t k d u i = a := by
  by_contra h
  exact ha ((outSlice T t k d u).miss V _ (x := a) (not_exists.mp h))

theorem tagDisjoint {e : Odd S} {i j : S.J} (h : tagCell T t k d i = tagCell T t k e j) :
    d = e := by
  obtain rfl : i = j := congrArg (fun x => x.2.2.1) h
  have h' : z T t k i + δ T t k d = z T t k i + δ T t k e := congrArg (fun x => x.2.2.2.2) h
  exact Subtype.ext (add_right_cancel (add_left_cancel h'))

theorem outDisjoint (u : Correction S.n) {e : Odd S} {i j : Fin S.n}
    (h : outCell T t k d u i = outCell T t k e u j) : d = e := by
  obtain rfl : i = j := congrArg (fun x => x.2.1) h
  have h' : y T t k u i + δ T t k d = y T t k u i + δ T t k e := congrArg (fun x => x.2.2.2) h
  exact Subtype.ext (add_right_cancel (add_left_cancel h'))

end QromOT.BatchOT.Grouped.Eight.Suite.Encoding.Transcript.LateSlots
