import QromOT.Grouped.EightPublicCorrection
noncomputable section
namespace QromOT.BatchOT.Grouped.Eight.Suite.Encoding
open Cslib Cslib.Quantum Cslib.Crypto.Protocols.UC Cslib.Crypto.Protocols.UC.Quantum
open Cslib.Crypto.Protocols.UC.Quantum.ProgrammableRO (State)
open Protocol QromOT.BatchOTq QromOT.BatchOT.Grouped.Eight.Ring
set_option synthInstance.maxSize 3000
set_option maxHeartbeats 1500000
variable {S : Suite}

namespace PublicRun
open Honest
open Finset Cslib.Probability.PMF
open scoped Classical BigOperators
local notation "𝒰" => Cslib.Probability.PMF.uniformOfFintype


open Transcript.LateSlots (Odd Tags Outputs overlay)
variable (T : S.Book) (s : S.TapeS) (k : S.KeysMsg) (r : Rows S.G) (L : Body S.G)
    (u : Correction S.n) (f : S.InputPairs → S.InputPairs)
    (U : Tags S) (V : Outputs S) (δ : Odd S) (w : S.J → Bit) (p : Fin S.n → Msg)

def visible : Script S :=
  let c := rho (table T) k L
  let tags := fun j v => (table T).tag s.η c j v
    (lam S.π δ.val v (mix ((table T).checks c j) r))
  fixed T s k r (L,tags) δ.val u f

def tagBase (j : S.J) := mix ((table T).checks (rho (table T) k L) j) r
def outBase (j : Fin S.n) := mix (S.B u.1 j) r
def tc (j : S.J) : S.Input .tag :=
  let z := tagBase T k r L j
  (s.η,rho (table T) k L,j,S.π z + 1,z + δ.val)
def oc (j : Fin S.n) : S.Input .output :=
  let z := outBase (S := S) r u j
  (s.ζ,j,S.π z + 1,z + δ.val)

def ts : Grouped.Slice (fun _ : S.Input .tag => Bit) S.J Bit where
  cell := ⟨tc T s k r L δ,by intro i j h; exact congrArg (fun x => x.2.2.1) h⟩
  code _ := Equiv.refl _

def os : Grouped.Slice (fun _ : S.Input .output => Msg) (Fin S.n) Msg where
  cell := ⟨oc s r u δ,by intro i j h; exact congrArg (fun x => x.2.1) h⟩
  code _ := Equiv.refl _

def changed := overlay T ((ts T s k r L δ).write U w) ((os s r u δ).write V p)

def cells : Set S.Address := {a | (∃ j, (⟨.tag,tc T s k r L δ j⟩ : S.Address) = a) ∨
    (∃ j, (⟨.output,oc s r u δ j⟩ : S.Address) = a)}

theorem apart : Pairwise (Function.onFun Disjoint (cells T s k r L u)) := by
  intro a b ne
  refine Set.disjoint_left.mpr ?_
  rintro _ (⟨i,rfl⟩|⟨i,rfl⟩) (⟨j,h⟩|⟨j,h⟩)
  · have e := eq_of_heq (Sigma.mk.inj h).2
    obtain rfl : j = i := congrArg (fun x => x.2.2.1) e
    apply ne
    have t : tagBase T k r L j + b.val = tagBase T k r L j + a.val :=
      congrArg (fun x => x.2.2.2.2) e
    exact Subtype.ext (add_left_cancel t.symm)
  · cases h
  · cases h
  · have e := eq_of_heq (Sigma.mk.inj h).2
    obtain rfl : j = i := congrArg (fun x => x.2.1) e
    apply ne
    have t : outBase (S := S) r u j + b.val = outBase (S := S) r u j + a.val :=
      congrArg (fun x => x.2.2.2) e
    exact Subtype.ext (add_left_cancel t.symm)

theorem off (x : S.Address) (h : x ∉ cells T s k r L u δ) :
    changed T s k r L u U V δ w p x = overlay T U V x := by
  rcases x with ⟨q,y⟩
  cases q <;> try rfl
  · exact (ts T s k r L δ).miss U w (fun i he =>
      h (.inl ⟨i,congrArg (fun x => (⟨.tag,x⟩ : S.Address)) he⟩))
  · exact (os s r u δ).miss V p (fun i he =>
      h (.inr ⟨i,congrArg (fun x => (⟨.output,x⟩ : S.Address)) he⟩))

end PublicRun
end QromOT.BatchOT.Grouped.Eight.Suite.Encoding
