import QromOT.Efficiency.Reduction.Honest
import QromOT.Efficiency.Reduction.Tape

namespace QromOT.BatchOT.Global.CertifiedFixed
open Cslib Cslib.Quantum Cslib.Crypto Cslib.Crypto.Protocols.UC Cslib.Crypto.Protocols.UC.Quantum
open QromOT.BatchOT.FS QromOT.BatchOT.FS.Domains QromOT.BatchOT.FS.Seeded
open QromOT.BatchOTq QromOT.BatchOTq.Receiver.Rows CertifiedHash
open Cslib.Probability.PMF (uniformOfFintype uniformOfFintype_map_equiv uniformOfFintype_prod)
open scoped BigOperators

set_option backward.isDefEq.respectTransparency false

variable {P : Params} {Sid : Type} {s : ℕ}

def targetDegree (c : Dom4 → ℕ) : ForeignSeed.Kind → ℕ
  | .inl _ => c .main
  | .inr none => c .packet
  | .inr (some false) => c .first
  | .inr (some true) => c .challenge

def mixedDegree (c : Dom4 → ℕ) (Q : ℕ) (d : queryDomain) : ℕ :=
  if d.1 then 2 * Q else targetDegree c d.2

abbrev MixedCoefficients (sid : Sid ↪ BitString s) (C : Codecs P) (c : Dom4 → ℕ) (Q : ℕ) :=
  (d : queryDomain) → Fin (mixedDegree c Q d) → BinaryField (domainWidth sid C d)

noncomputable def mixedLength (sid : Sid ↪ BitString s) (C : Codecs P) (c : Dom4 → ℕ) (Q : ℕ) : ℕ :=
  ∑ i : Fin 22, mixedDegree c Q (domainIndex.symm i) * domainWidth sid C (domainIndex.symm i)

abbrev HonestTape (sid : Sid ↪ BitString s) (C : Codecs P) (c : Dom4 → ℕ) (Q : ℕ) :=
  BitString (mixedLength sid C c Q)

theorem mixedLength_bound (sid : Sid ↪ BitString s) (C : Codecs P) (c : Dom4 → ℕ)
    (Q : ℕ) {K W : ℕ} (hk : ∀ d, mixedDegree c Q d ≤ K) (hw : ∀ d, domainWidth sid C d ≤ W) :
    mixedLength sid C c Q ≤ 22 * (K * W) := by
  unfold mixedLength
  calc
    _ ≤ ∑ _ : Fin 22, K * W := Finset.sum_le_sum fun i _ => Nat.mul_le_mul (hk _) (hw _)
    _ = _ := by simp

private noncomputable def mixedIndex (sid : Sid ↪ BitString s) (C : Codecs P)
    (c : Dom4 → ℕ) (Q : ℕ) :
    Fin (mixedLength sid C c Q) ≃ (Σ d : queryDomain,
      Fin (mixedDegree c Q d * domainWidth sid C d)) :=
  finSigmaFinEquiv.symm.trans (Equiv.sigmaCongrLeft
    (β := fun d => Fin (mixedDegree c Q d * domainWidth sid C d)) domainIndex.symm)

private theorem mixedWidth_ne_zero (sid : Sid ↪ BitString s) (C : Codecs P) (d : queryDomain) :
    domainWidth sid C d ≠ 0 := by
  rcases d with ⟨_ | _, i⟩ <;> simp [domainWidth, Coordinates.fieldWidth]

set_option maxHeartbeats 1000000 in
noncomputable def mixedSeedTape (sid : Sid ↪ BitString s) (C : Codecs P)
    (c : Dom4 → ℕ) (Q : ℕ) :
    HonestTape sid C c Q ≃ MixedCoefficients sid C c Q where
  toFun tape d :=
    seedTape (mixedWidth_ne_zero sid C d) fun j => tape ((mixedIndex sid C c Q).symm ⟨d,j⟩)
  invFun seed j :=
    let d := mixedIndex sid C c Q j
    (seedTape (mixedWidth_ne_zero sid C d.1)).symm (seed d.1) d.2
  left_inv tape := by funext j; simp
  right_inv seed := by
    funext d
    let unpack : (Σ e : queryDomain, Fin (mixedDegree c Q e * domainWidth sid C e)) → Bool :=
      fun e => (seedTape (mixedWidth_ne_zero sid C e.1)).symm (seed e.1) e.2
    change (seedTape (mixedWidth_ne_zero sid C d))
      (fun j => unpack (mixedIndex sid C c Q ((mixedIndex sid C c Q).symm ⟨d, j⟩))) = seed d
    exact (congrArg (seedTape (mixedWidth_ne_zero sid C d))
      (funext fun j => congrArg unpack ((mixedIndex sid C c Q).apply_symm_apply ⟨d, j⟩))).trans
      ((seedTape (w := domainWidth sid C d) (k := mixedDegree c Q d)
        (mixedWidth_ne_zero sid C d)).apply_symm_apply (seed d))

noncomputable def mixedSeedEquiv (sid : Sid ↪ BitString s) (C : Codecs P)
    (c : Dom4 → ℕ) (Q : ℕ) :
    MixedCoefficients sid C c Q ≃ TargetSeedState (target C) c ×
      ForeignSeed.Seed (foreign sid C) (2 * Q) where
  toFun seeds :=
    (((fun d _ => seeds (false, .inl d), seeds (false, .inr none)),
      (fun _ => seeds (false, .inr (some false)), fun _ => seeds (false, .inr (some true)))),
      fun i _ => seeds (true, i))
  invFun p d := match d with
    | (false, .inl i) => p.1.1.1 i ()
    | (false, .inr none) => p.1.1.2
    | (false, .inr (some false)) => p.1.2.1 ()
    | (false, .inr (some true)) => p.1.2.2 ()
    | (true, i) => p.2 i ()
  left_inv seeds := by
    funext d
    rcases d with ⟨_ | _, d | (_ | (_ | _))⟩ <;> rfl
  right_inv p := by
    obtain ⟨⟨⟨m, b⟩, f, c⟩, t⟩ := p
    have hm : (fun i (_ : Unit) => m i ()) = m := by funext _ u; cases u; rfl
    have hf : (fun _ : Unit => f ()) = f := by funext u; cases u; rfl
    have hc : (fun _ : Unit => c ()) = c := by funext u; cases u; rfl
    have ht : (fun i (_ : Unit) => t i ()) = t := by funext _ u; cases u; rfl
    exact Prod.ext (Prod.ext (Prod.ext hm rfl) (Prod.ext hf hc)) ht

noncomputable def honestTapeEquiv (sid : Sid ↪ BitString s) (C : Codecs P)
    (c : Dom4 → ℕ) (Q : ℕ) :=
  (mixedSeedTape sid C c Q).trans (mixedSeedEquiv sid C c Q)

variable [Nonempty P.Table] [Nonempty P.Seed] [Nonempty P.OutSeed]

omit [Nonempty P.OutSeed] in
private theorem honestSeedDraw_uniform (h : Seeded.Hashes P) (c : Dom4 → ℕ) :
    (honestSeedDraw h c).eval = uniformOfFintype (TargetSeedState h c) := by
  refine Eq.trans ?_ (targetInitUniform h c)
  let L := QMachine.Parallel.pair (sMain h (c .main)) (sBind h (c .packet))
  let R := QMachine.Parallel.pair (sFirst h (c .first)) (sChal h (c .challenge))
  have he : (honestSeedDraw h c).eval =
      (do let l ← L.init; let r ← R.init; pure (l,r)).eval := by
    simp only [honestSeedDraw, L, R, QMachine.Parallel.pair, ProbComp.eval_bind,
      ProbComp.eval_pure, PMF.pure_bind, PMF.bind_bind]
  rw [he]
  change (do let l ← L.init; let r ← R.init; pure (l,r)).eval =
    (do let r ← R.init; let l ← L.init; pure (l,r)).eval
  simp only [ProbComp.eval_bind, ProbComp.eval_pure]
  exact PMF.bind_comm ..

variable [Session Sid] [DecidableEq Sid] [Nonempty P.RowPub]
  [Nonempty {Δ : P.L // P.π Δ = 1}] [Nonempty P.Salt] [Nonempty P.Offset] [Nonempty P.OutSalt]
  {AQ AR : Type} {LA : ℕ → AQ → Type}

noncomputable def honestTapeTest (sidCode : Sid ↪ BitString s) (C : Codecs P)
    (sid : Sid) (encS : ProbComp P.EncCoins) (keyS : ProbComp P.KeyCoins)
    (H : RowHiding P) (budget : ℕ → ℕ)
    (t : ∀ k, HonestTape sidCode C (honestDegrees P budget k) (budget k))
    (A : AuthenticatedReceiver.RealAdv P sid AQ AR LA)
    (Z : AuthHonestLocal.Env (P := P) (AQ := AQ) (AR := AR) (LA := LA) sid ∅) :=
  let seeds := fun k => honestTapeEquiv sidCode C (honestDegrees P budget k) (budget k) (t k)
  honestTest sid encS keyS H (target C) (foreign sidCode C) budget
    (fun k => (seeds k).1) (fun k => (seeds k).2) A Z

set_option maxHeartbeats 1500000 in
theorem honest_readOnly_tape (sidCode : Sid ↪ BitString s) (C : Codecs P)
    (sid : Sid) (encS : ProbComp P.EncCoins) (keyS : ProbComp P.KeyCoins)
    (H : RowHiding P) (budget : ℕ → ℕ)
    (A : AuthenticatedReceiver.RealAdv P sid AQ AR LA)
    (Z : AuthHonestLocal.Env (P := P) (AQ := AQ) (AR := AR) (LA := LA) sid ∅)
    (k : ℕ) (z : List Bool) (ch : CorruptSender.Lattice.Challenge P) :
    readOnlyTest (CertifiedHonest.fullySeededKeyTest sid encS keyS H
      (target C) (foreign sidCode C) A Z budget) k z ch =
      (uniformOfFintype (HonestTape sidCode C (honestDegrees P budget k) (budget k))).bind
        fun t => readOnlyTest (honestTapeTest sidCode C sid encS keyS H budget
          (Function.update (fun _ _ => false) k t) A Z) k z ch := by
  let defSeeds := fun j => honestTapeEquiv sidCode C (honestDegrees P budget j) (budget j)
    (fun _ => false)
  let f := fun p : TargetSeedState (target C) (honestDegrees P budget k) ×
      ForeignSeed.Seed (foreign sidCode C) (2 * budget k) =>
    readOnlyTest (honestTest sid encS keyS H (target C) (foreign sidCode C) budget
      (Function.update (fun j => (defSeeds j).1) k p.1)
      (Function.update (fun j => (defSeeds j).2) k p.2) A Z) k z ch
  let e := honestTapeEquiv sidCode C (honestDegrees P budget k) (budget k)
  refine (honest_readOnly_mixture sid encS keyS H (target C) (foreign sidCode C)
    budget A Z k z ch (fun j => (defSeeds j).1) (fun j => (defSeeds j).2)).trans ?_
  rw [honestSeedDraw_uniform, ProbComp.eval_uniform]
  change ((uniformOfFintype _).bind fun cf => (uniformOfFintype _).bind fun ct => f (ct, cf)) = _
  rw [PMF.bind_comm]
  have hp := uniformOfFintype_prod (TargetSeedState (target C) (honestDegrees P budget k))
    (ForeignSeed.Seed (foreign sidCode C) (2 * budget k))
  have hm : ((uniformOfFintype _).bind fun ct => (uniformOfFintype _).bind fun cf => f (ct, cf)) =
      (uniformOfFintype _).bind (f ∘ e) := by
    rw [← PMF.bind_map, uniformOfFintype_map_equiv]
    symm
    rw [← hp, PMF.bind_bind]
    apply congrArg (PMF.bind _)
    funext a
    rw [PMF.bind_map]
    rfl
  refine hm.trans (congrArg (PMF.bind _) (funext ?_))
  intro t
  simp only [Function.comp_apply, f, honestTapeTest, readOnlyTest, honestTest,
    Function.update_self, e]

end QromOT.BatchOT.Global.CertifiedFixed
