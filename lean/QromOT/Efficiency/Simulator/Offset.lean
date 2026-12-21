import QromOT.Efficiency.Simulator.Validity
import CslibFrontier.Computability.Machines.Turing.MultiTape.Probabilistic.CoinTape

/-! # The exact offset marginal of the current controller initializer -/

noncomputable section
set_option backward.isDefEq.respectTransparency false
namespace QromOT.BatchOT.Global.SimQPT

open Cslib Cslib.Crypto.Protocols.UC Cslib.Crypto.Protocols.UC.Quantum
open Cslib.Probability Turing.MultiTapeTM
open QromOT.BatchOT QromOT.BatchOTq Compact Receiver.Glue Receiver.Rows

variable {P : Params} {Sid : Type} [Session Sid] [DecidableEq Sid]
  [Nonempty P.Table] [Nonempty P.Seed] [Nonempty P.Offset] [Nonempty P.OutSeed]
  [Nonempty P.Salt] [Nonempty P.OutSalt] [Nonempty {Δ : P.L // P.π Δ = 1}]

omit [Session Sid] [DecidableEq Sid] [Nonempty P.Table] [Nonempty P.Seed] [Nonempty P.OutSeed]
  [Nonempty P.Salt] [Nonempty P.OutSalt] [Nonempty {Δ : P.L // P.π Δ = 1}] in
theorem rows_offset (encS : ProbComp P.EncCoins) :
    ((rowsPart P encS).coinS.eval.map (fun x : RCoin P => x.1)) =
      (ProbComp.uniform P.Offset).eval := by
  unfold rowsPart
  simp only [ProbComp.eval_bind, ProbComp.eval_pure, PMF.map_bind, PMF.pure_map]
  conv_lhs =>
    enter [2, d₀, 2, d₁]
    rw [PMF.bind_const]
  conv_lhs =>
    enter [2, d₀]
    rw [PMF.bind_const]
  exact PMF.bind_pure _

omit [Nonempty P.OutSeed] [Nonempty {Δ : P.L // P.π Δ = 1}] in
theorem receiver_offset (sid : Sid) (encS : ProbComp P.EncCoins) (k : ℕ) :
    ((((AuthenticatedReceiver.core sid encS).machine k {1}).init).eval.map
      (fun x : ReceiverRuntime.Memory P => x.core.ξ.1)) =
      (ProbComp.uniform P.Offset).eval := by
  change (((fun core => (⟨core,none⟩ : ReceiverRuntime.Memory P)) <$>
      (ReceiverCore.controller encS).init).eval.map (fun s => s.core.ξ.1)) = _
  rw [ProbComp.eval_map, PMF.map_comp]
  unfold ReceiverCore.controller
  simp only [ProbComp.eval_bind, ProbComp.eval_pure, PMF.map_bind, PMF.pure_map, Function.comp_apply]
  conv_lhs =>
    enter [2, r, 2, η, 2, ξ, 2, ζ, 2, h]
    rw [PMF.bind_const]
  conv_lhs =>
    enter [2, r, 2, η, 2, ξ, 2, ζ]
    rw [PMF.bind_const]
  conv_lhs =>
    enter [2, r, 2, η, 2, ξ]
    rw [PMF.bind_const]
  conv_lhs =>
    enter [2, r, 2, η]
    change (rowsPart P encS).coinS.eval.map (fun ξ : RCoin P => ξ.1)
    rw [rows_offset]
  simp only [PMF.bind_const]

/-- An exact strictly timed fair-coin implementation of a uniform marginal
requires that the marginal's cardinality divide a power of two. -/
theorem card_dvd_pow_of_uniform_marginal
    {X Y Z : Type} [Fintype Z] [Nonempty Z] (i : X ↪ List Bool) (o : Y ↪ List Bool)
    (prog : X → ProbComp Y) (f : Y → Z) (x : X)
    (hp : IsPPTOn i o prog)
    (hu : (prog x).eval.map f = (ProbComp.uniform Z).eval) :
    ∃ n : ℕ, Fintype.card Z ∣ 2 ^ n := by
  classical
  obtain ⟨k, State, _, tm, c, d, hr⟩ := hp.exists_halting_polyClock
  let n := c * ((i x).length + 1)^d
  let z : Z := Classical.choice ‹Nonempty Z›
  let read : List Bool → Z := fun b => (Function.partialInv o b).elim z f
  have he : read ∘ o = f := funext fun y => by simp [read, Function.partialInv_left o.injective]
  have hw := congrArg (PMF.map read) (hr x).1
  rw [PMF.map_comp, he, hu, tm.eval_runClosed_eq_map_coins, PMF.map_comp] at hw
  change ((ProbComp.uniform Z).eval) = (BitString.uniformList n).map (read ∘ fun coins => tm.runClosedCoins coins (i x)) at hw
  have ha := congrArg (fun p : PMF Z => p z) hw
  rw [ProbComp.eval_uniform, Cslib.Probability.PMF.uniformOfFintype_apply, BitString.uniformList_map_apply] at ha
  let q := (Finset.univ.filter fun r : Fin n → Bool => read (tm.runClosedCoins (List.ofFn r) (i x)) = z).card
  change (Fintype.card Z : ENNReal)⁻¹ = (q : ENNReal) / 2^n at ha
  have hh := congrArg ENNReal.toReal ha
  simp only [ENNReal.toReal_inv, ENNReal.toReal_div, ENNReal.toReal_natCast, ENNReal.toReal_pow,
    ENNReal.toReal_ofNat] at hh
  have hd : (Fintype.card Z : ℝ) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero
  have ht : (2 ^ n : ℝ) ≠ 0 := pow_ne_zero _ (by norm_num)
  have hn : (2 ^ n : ℝ) = (Fintype.card Z : ℝ) * (q : ℝ) := by
    field_simp [hd,ht] at hh
    nlinarith
  exact ⟨n,q,by exact_mod_cast hn⟩

end QromOT.BatchOT.Global.SimQPT
