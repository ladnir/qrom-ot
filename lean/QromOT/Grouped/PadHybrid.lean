module

public import QromOT.Grouped.PadSlice

/-!
# Quantum comparison between a real difference and the cancellation tweak

The tails of every branch except the retained one per group have already
been replaced. The prefix may decide on the first message adaptively. The
continuation sees the response and can choose both its correction and the
sender inputs later. It implements the public oracle outside the pad slice.
-/

@[expose] public noncomputable section
namespace QromOT.BatchOT.Grouped.Shape

open Cslib Cslib.Quantum Cslib.Crypto.Protocols.UC Cslib.Crypto.Protocols.UC.Quantum
open QromOT.BatchOTq.Receiver.Rows PadSwap
open scoped BigOperators
open Finset

variable {P : Params} {S : Shape P} [Disclosure S.codec] (H : RowHiding P)
  {a b : ℕ} {Ω W R : Type} [Wires W] [Fintype R] [DecidableEq R]
  (decode : Word a → Option ((S.G × S.A) × P.L))
  (enc : S.G × S.A → P.L → (S.I → P.L) → Word b)
  (ρ : Init W R) (pre : Prog a b W Ω) (k : Ω → S.First)
  (post : Ω → S.Response → (P.Pairs → Correction P → Payload P) → Prog a b W Bool)
  (T : S.Table) (s : S.Sender) (v : Tails H S) (h : BitVec P.wb)

def after (D : Ω → P.L) (r : P.Row → P.L) (ω : Ω) (V : S.View) : Prog a b W Bool :=
  let c := preview T (k ω) h
  let δ := s.difference.val + gamma T c
  let t := {s with base := r}
  post ω (packet H T t (k ω) (only (S.retain H T (k ω))) v (exposed r (D ω) V),
    tags T t c δ) (fun M => send T t M δ)

def viewFor (priv : Bool) (x : S.Draw) (ω : Ω) : S.View :=
  let keep := Function.uncurry (only (S.retain H T (k ω)))
  if priv then fakeView keep x else realView keep x.1 x.2.1

def codeFor (D : Ω → P.L) (priv : Bool) (r : P.Row → P.L) (x : S.Draw) :=
  pre >>= fun ω => after H k post T s v h D r ω (viewFor H k T priv x ω)

def edge (D : Ω → P.L) (priv : Bool) : ℝ :=
  𝔼 r, 𝔼 x : S.Draw, (PadSwap.run decode enc ρ x.2.1
    (codeFor H pre k post T s v h D priv r x) true).toReal

def calls (D : Ω → P.L) (Q : ℕ) : Prop := ∀ r x,
  OracleComp.IsCostBounded (portCost (fun _ : Query a b => 1))
    (codeFor H pre k post T s v h D true r x) Q

variable [Fintype Ω] [Nonempty (Shift P.L)]

theorem pad_step (D : Ω → P.L) {Q : ℕ} (hQ : calls H pre k post T s v h D Q) :
    |edge H decode enc ρ pre k post T s v h D false -
      edge H decode enc ρ pre k post T s v h D true| ≤
        Q * 2 / √(Fintype.card (Shift P.L)) := by
  unfold edge
  rw [← expect_sub_distrib]
  refine (abs_expect_le _ _).trans (expect_le univ_nonempty fun r _ => ?_)
  exact two_stage decode enc ρ (fun ω => Function.uncurry (only (S.retain H T (k ω))))
    pre (after H k post T s v h D r) (hQ r)

omit [Nonempty (Shift P.L)] in
theorem private_eq (both : Passive.BothTails P H) :
    edge H decode enc ρ pre k post T s v h (fun _ => s.difference.val) true =
      edge H decode enc ρ pre k post T s v h (fun ω => gamma T (preview T (k ω) h)) true := by
  classical
  let F (ω : Ω) (J : S.PadTable) (L : S.Response) (Y : P.Pairs → Correction P → Payload P) :=
    (PadSwap.run decode enc ρ J
      (pre >>= fun t => if t = ω then post ω L Y else pure false) true).toReal
  have cut (D : Ω → P.L) (r : P.Row → P.L) (x : S.Draw) :
      (PadSwap.run decode enc ρ x.2.1 (codeFor H pre k post T s v h D true r x) true).toReal =
        ∑ ω, (PadSwap.run decode enc ρ x.2.1 (pre >>= fun t =>
          if t = ω then after H k post T s v h D r ω (viewFor H k T true x ω) else pure false)
            true).toReal := by
    unfold codeFor
    rw [split_run]
    refine sum_congr rfl fun ω _ => ?_
    have e (t : Ω) : (if t = ω then after H k post T s v h D r t (viewFor H k T true x t)
        else (pure false : Prog a b W Bool)) =
        (if t = ω then after H k post T s v h D r ω (viewFor H k T true x ω) else pure false) := by
      split <;> simp_all only
    rw [funext e]
  simp only [edge, cut, expect_sum_comm]
  exact sum_congr rfl fun ω _ => middle (S.retain H T (k ω)) H both T s (k ω) v
    (preview T (k ω) h) (F ω)

theorem pads_cancel (both : Passive.BothTails P H) {Q : ℕ}
    (hΔ : calls H pre k post T s v h (fun _ => s.difference.val) Q)
    (hγ : calls H pre k post T s v h (fun ω => gamma T (preview T (k ω) h)) Q) :
    |edge H decode enc ρ pre k post T s v h (fun _ => s.difference.val) false -
      edge H decode enc ρ pre k post T s v h (fun ω => gamma T (preview T (k ω) h)) false| ≤
        2 * (Q * 2 / √(Fintype.card (Shift P.L))) := by
  have h₁ := pad_step H decode enc ρ pre k post T s v h _ hΔ
  have h₂ := pad_step H decode enc ρ pre k post T s v h _ hγ
  rw [private_eq H decode enc ρ pre k post T s v h both] at h₁
  rw [two_mul]
  exact (abs_sub_le _ _ _).trans (add_le_add h₁ ((abs_sub_comm ..).le.trans h₂))

end QromOT.BatchOT.Grouped.Shape
