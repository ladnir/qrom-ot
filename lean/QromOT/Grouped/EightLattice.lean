import QromOT.Grouped.EightKeyTest

/-! # The exact column challenge for the one-head construction

One sample for each group has an independent matrix, two secret polynomials
and three error polynomials. Only the matrix and the three public polynomials
are inputs to the reduction test. -/

noncomputable section
namespace QromOT.BatchOT.Grouped.Eight.Lattice
open Cslib Cslib.Probability.PMF QromOT.BatchOTq
open QromOT.BatchOT.Grouped.Eight.Ring Suite
open scoped Classical BigOperators
local notation "𝒰" => Cslib.Probability.PMF.uniformOfFintype
set_option synthInstance.maxSize 3000
set_option maxHeartbeats 1200000

abbrev Draw := Fin 512 → Fin 32
abbrev Tape := (Draw × Draw) × (Fin 3 → Draw)

def ternary (x : Fin 32) : ZMod q :=
  if x.val < 3 then -1 else if x.val < 29 then 0 else 1

theorem masses :
    (Finset.univ.filter (fun x => ternary x = -1)).card = 3 ∧
    (Finset.univ.filter (fun x => ternary x = 0)).card = 26 ∧
    (Finset.univ.filter (fun x => ternary x = 1)).card = 3 := by
  decide +kernel

def poly (x : Draw) : R := Negacyclic.ofCoeffs (ternary ∘ x)

def secret (x : Tape) := (poly x.1.1,poly x.1.2)
def error (x : Tape) : Triple := fun i => poly (x.2 i)

def publicKey (A : Ring.Matrix) (x : Tape) : Triple :=
  fun i => A.1 i * (secret x).1 + A.2 i * (secret x).2 + error x i

abbrev Decoder := (R × R) → (R × R) → Head → Hint → FieldVector → Seed

abbrev suite (S : Suite) (dec : Decoder) : Suite :=
  { S with SK := Tape, pub := publicKey, decode := fun o t => dec o (secret t) }

abbrev Instance (G : Type) := (G → Ring.Matrix) × (G → Triple)

variable {G : Type} [Fintype G] [DecidableEq G]

def mlwe (G : Type) [Fintype G] [DecidableEq G] (real : Bool) : PMF (Instance G) :=
  (𝒰 (G → Ring.Matrix)).bind fun A =>
    if real then (𝒰 (G → Tape)).map fun x => (A,fun i => publicKey (A i) (x i))
    else (𝒰 (G → Triple)).map fun U => (A,U)

def gap (test : Instance G → PMF Bool) :=
  |(((mlwe G true).bind test) true).toReal - (((mlwe G false).bind test) true).toReal|

def key : ProbComp Tape := ProbComp.uniform Tape

variable (S : Suite) (dec : Decoder)

theorem law (b : Bool) :
    Switch.challenge (S := suite S dec) key b = mlwe S.G b := by
  unfold Switch.challenge key
  simp only [Passive.Tails.samplePi_uniform (ι := S.G) (α := Tape)]
  rfl

theorem fee (test : Switch.Test (suite S dec)) :
    Switch.advantage (S := suite S dec) key test = gap (G := S.G) test := by
  rw [Switch.advantage,law,law]
  rfl

def tests (V : Switch.View (suite S dec)) (B : Finset Digit) :
    List Digit → List (Instance S.G → PMF Bool)
  | [] => []
  | a :: l => Switch.test (S := suite S dec) key V (B ∪ l.toFinset) a :: tests V B l

theorem test_count (V : Switch.View (suite S dec)) (a : Digit) :
    (tests S dec V {a} (Finset.univ.erase a).toList).length = 7 := by
  have h (l : List Digit) : (tests S dec V {a} l).length = l.length := by
    induction l <;> simp_all [tests]
  rw [h,Finset.length_toList,Finset.card_erase_of_mem (Finset.mem_univ _),Finset.card_univ]
  simp [Digit]

theorem fees (V : Switch.View (suite S dec)) (B : Finset Digit) (l : List Digit) :
    Switch.chain (S := suite S dec) key V B l = ((tests S dec V B l).map (gap (G := S.G))).sum := by
  induction l with
  | nil => simp [Switch.chain,tests]
  | cons a l ih =>
    rw [Switch.chain,tests,List.map_cons,List.sum_cons,fee,ih]

end QromOT.BatchOT.Grouped.Eight.Lattice
