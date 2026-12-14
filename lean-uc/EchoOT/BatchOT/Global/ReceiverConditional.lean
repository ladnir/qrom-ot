import EchoOT.BatchOT.Global.ReceiverProgramming

/-! # The packet-programming bound conditional on all other hash tables

Fix the other sessions, the target main and FS tables, and the sender's
private tape apart from the fresh salt. A context depending on those values
can still choose its first effective keys through arbitrary coherent queries.
Only the target binding table, shadow, digest and salt are sampled below.
-/
noncomputable section
namespace EchoOT.BatchOT.Global.ReceiverConditional
open Cslib Cslib.Quantum Cslib.Crypto.Protocols.UC Cslib.Crypto.Protocols.UC.Quantum
open EchoOT.BatchOT EchoOT.BatchOTq FourPort FixedTables Programmable ReceiverProgramming
open ReceiverHybridBridge ReceiverTableLaw ReceiverHybridSource
local notation "𝒰" => Cslib.Probability.PMF.uniformOfFintype
variable {P : Params} {Sid : Type} {a b : ℕ} [DecidableEq Sid] [Nonempty P.Salt]

def tapes (base : Sid → Tables P) (sid : Sid) (c : SendCoins P) : ProbComp (Draw P Sid) := do
  let H ← ProbComp.uniform P.BindTable
  let U ← ProbComp.uniform P.BindTable
  let h ← ProbComp.uniform (BitVec P.wb)
  return ⟨putBind base sid H,c,U,h⟩

def game (prog : Bool) (L : Layout P Sid a b) (sid : Sid) (base : Sid → Tables P)
    (c : SendCoins P) (Z : Environment P a b) (κ : ℕ) (z : List Bool) : PMF Bool :=
  stockMixture L sid (tapes base sid c) Draw.bank (source prog sid) (release prog sid) Z κ z

def changed (prog : Bool) (L : Layout P Sid a b) (sid : Sid) (base : Sid → Tables P)
    (c : SendCoins P) (Z : Environment P a b) (κ : ℕ) (z : List Bool) : PMF Bool :=
  (ReceiverShadow.machine L sid (ReceiverShadow.initial (tapes base sid c) fun d n =>
    ReceiverShadow.shadow L sid {tables := d.bank} {} d.auxiliary
      (fun salt => fire sid (source prog sid d salt) (release prog sid d salt)) n)).run
      (Z κ z) (Z.init κ z)

theorem hop (prog : Bool) (L : Layout P Sid a b) (sid : Sid) (base : Sid → Tables P)
    (c : SendCoins P) (Z : Environment P a b) (κ : ℕ) (z : List Bool)
    {Q : ℕ} (hQ : OracleComp.IsCostBounded
      (portCost (ReceiverShadow.publicCost (P := P) (K := P.Flight1))) (Z κ z) Q) (E : Set Bool) :
    |((changed prog L sid base c Z κ z).toOuterMeasure E).toReal -
      ((game prog L sid base c Z κ z).toOuterMeasure E).toReal| ≤ 2 * Q / √(Fintype.card P.Salt) :=
  shadow_stock_distance L sid (tapes base sid c) Draw.bank Draw.auxiliary
    (source prog sid) (release prog sid) Z κ z hQ E

omit [Nonempty P.Salt] in
/-- Swapping the selected slice preserves the joint uniform law conditional
on every table except this SID's binding table. -/
theorem swap_slice (base : Sid → Tables P) (sid : Sid) (n : P.Salt) {α : Type}
    (f : (Sid → Tables P) → (Sid → Tables P) → PMF α) :
    ((𝒰 P.BindTable).bind fun H => (𝒰 P.BindTable).bind fun U =>
      f (putBind base sid H) (shadowSplice (putBind base sid H) sid n U)) =
    (𝒰 P.BindTable).bind fun H => (𝒰 P.BindTable).bind fun G =>
      f (shadowSplice (putBind base sid H) sid n G) (putBind base sid H) := by
  simp only [splice_put]
  exact Receiver.Bind.shadow_change (Receiver.Bind.saltSlice P n) (Equiv.refl P.Packet)
    (fun H K => f (putBind base sid H) (putBind base sid K))


theorem prefix_law (prog : Bool) (L : Layout P Sid a b) (sid : Sid) (base : Sid → Tables P)
    (c : SendCoins P) (Z : Environment P a b) (κ : ℕ) (z : List Bool) :
    changed prog L sid base c Z κ z =
      (𝒰 P.Salt).bind fun n => (𝒰 P.BindTable).bind fun H =>
      (𝒰 P.BindTable).bind fun G => (𝒰 (BitVec P.wb)).bind fun h =>
        conditioned prog L sid (shadowSplice (putBind base sid H) sid n G)
          (putBind base sid H) c n h Z κ z := by
  unfold changed
  rw [shadow_draw_eq]
  simp only [tapes,ProbComp.eval_bind,ProbComp.eval_pure,ProbComp.eval_uniform,PMF.bind_bind,PMF.pure_bind]
  calc
    _ = (𝒰 P.Salt).bind (fun n => (𝒰 P.BindTable).bind fun H =>
      (𝒰 P.BindTable).bind fun U => (𝒰 (BitVec P.wb)).bind fun h =>
      conditioned prog L sid (putBind base sid H) (shadowSplice (putBind base sid H) sid n U)
        c n h Z κ z) := by simp only [PMF.bind_comm (𝒰 P.Salt)]
    _ = _ := by
      apply congrArg (PMF.bind _)
      funext n
      exact swap_slice base sid n (fun post pre =>
        (𝒰 (BitVec P.wb)).bind fun h => conditioned prog L sid post pre c n h Z κ z)

theorem read_program_distance (L : Layout P Sid a b) (sid : Sid) (base : Sid → Tables P)
    (c : SendCoins P) (Z : Environment P a b) (κ : ℕ) (z : List Bool)
    {Q : ℕ} (hQ : OracleComp.IsCostBounded
      (portCost (ReceiverShadow.publicCost (P := P) (K := P.Flight1))) (Z κ z) Q) (E : Set Bool) :
    |((game false L sid base c Z κ z).toOuterMeasure E).toReal -
      ((game true L sid base c Z κ z).toOuterMeasure E).toReal| ≤ 4 * Q / √(Fintype.card P.Salt) := by
  have mid : changed false L sid base c Z κ z = changed true L sid base c Z κ z := by
    rw [prefix_law,prefix_law]
    apply congrArg (PMF.bind _)
    funext n
    apply congrArg (PMF.bind _)
    funext H
    exact conditioned_middle_exact L sid (putBind base sid H) c n Z κ z
  have l := hop false L sid base c Z κ z hQ E
  have r := hop true L sid base c Z κ z hQ E
  rw [mid,abs_sub_comm] at l
  calc
    _ ≤ _ := (abs_sub_le _ _ _).trans (add_le_add l r)
    _ = _ := by ring

end EchoOT.BatchOT.Global.ReceiverConditional
