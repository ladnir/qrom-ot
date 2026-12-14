import QromOT.Security.FiatShamir.NativeFSRank
import QromOT.Security.Sender.Back.Step7

/-! # The correction and future payload decoder at a fixed FS response
The simulator samples a raw choice and uses the actual verification rule.
On acceptance it sends a uniform correction. Its decoder forms both messages
for any later payload without using the honest OT choice.
-/
noncomputable section
namespace QromOT.BatchOT.FS
open QromOT.BatchOTq Cslib Cslib.Quantum CorruptSender
open QromOT.BatchOTq.Sender.Back
open scoped Classical
local notation "𝒰" => Cslib.Probability.PMF.uniformOfFintype
variable {P : Params}

abbrev Decision (P : Params) := Option P.Flight5 × (P.Flight6 → Option P.Output)

def branchCoins (k : P.Row → ZMod 2 → P.KeyCoins) (b : P.Row → ZMod 2)
    (ab : P.OutSeed) (ρ : P.Seed) : RecvCoins P :=
  ⟨b,fun i => k i (b i),fun _ => 0,fun _ => 0,ρ,ab⟩

/-- The actual FS check, correction and honest decoder on the selected key of each row. -/
def honestDecision (T : P.Table) (H : Hashes P) (G : P.BindTable) (d : BitVec P.wb)
    (k : P.Row → ZMod 2 → P.KeyCoins) (f : P.Flight4) (ab : P.OutSeed)
    (σ : P.Choice) (b : P.Row → ZMod 2) : Decision P :=
  let c := branchCoins k b ab (H.challenge (d,G f.1))
  let lab := check T H G c d f
  (Receiver.flight5 c σ lab,fun y => Receiver.output T c σ lab (some y))

/-- The simulator's effective sender inputs at a subsequent payload. -/
def decodedPairs (cfg : SimConfig P) (T : P.Table) (V : View P)
    (k : P.Row → ZMod 2 → P.KeyCoins) (f : P.Flight4) (ab : P.OutSeed)
    (b : P.Row → ZMod 2) (u : P.Choice) (y : P.Flight6) : P.Pairs :=
  simPairs (T.out y.1) ((findClass cfg V k f b).getD 0) (outLabel V k f b ab) u y.2

def selectedDecision (cfg : SimConfig P) (T : P.Table) (V : View P)
    (k : P.Row → ZMod 2 → P.KeyCoins) (f : P.Flight4) (ab : P.OutSeed)
    (σ : P.Choice) (b : P.Row → ZMod 2) (u : P.Choice) : Decision P :=
  (some (ab,u),fun y => some (fun j => decodedPairs cfg T V k f ab b u y j (σ j)))

private theorem accepts_eq (T : P.Table) (H : Hashes P) (G : P.BindTable) (d : BitVec P.wb)
    (k : P.Row → ZMod 2 → P.KeyCoins) (f : P.Flight4) (ab : P.OutSeed) (b : P.Row → ZMod 2) :
    let ρ := H.challenge (d,G f.1)
    let V := T.viewAt f.1.1 ρ
    check T H G (branchCoins k b ab ρ) d f =
      if formatsOk f.1 && passes V k f b then some (labelsAt V k f.1 b) else none := by
  dsimp only
  simp only [check, formatsOk, Bool.and_eq_true, decide_eq_true_eq]
  rfl

/-- A rejected response produces neither a correction nor a usable decoder. -/
theorem rejectedDecision (T : P.Table) (H : Hashes P) (G : P.BindTable) (d : BitVec P.wb)
    (k : P.Row → ZMod 2 → P.KeyCoins) (f : P.Flight4) (ab : P.OutSeed)
    (σ : P.Choice) (b : P.Row → ZMod 2)
    (h : (formatsOk f.1 && passes (T.viewAt f.1.1 (H.challenge (d,G f.1))) k f b) = false) :
    honestDecision T H G d k f ab σ b = (none,fun _ => none) := by
  dsimp only [honestDecision]
  rw [accepts_eq]
  simp [h,Receiver.flight5,Receiver.output]

private theorem decode_eq (cfg : SimConfig P) (rows : ∀ i, i ∈ cfg.rows) (solve : cfg.solve.Correct)
    (T : P.Table) (H : Hashes P) (G : P.BindTable) (d : BitVec P.wb)
    (k : P.Row → ZMod 2 → P.KeyCoins) (f : P.Flight4) (ab : P.OutSeed) (σ : P.Choice)
    (fmt : formatsOk f.1 = true)
    (V : View P) (vdef : V = T.viewAt f.1.1 (H.challenge (d,G f.1)))
    (good : ¬ StatBad V k f ab) {b b' : P.Row → ZMod 2}
    (hb : passes V k f b = true) (hb' : passes V k f b' = true) :
    honestDecision T H G d k f ab σ b = selectedDecision cfg T V k f ab σ b' (uOf V k f ab σ b) := by
  dsimp only [honestDecision]
  rw [accepts_eq, ← vdef, fmt, hb]
  apply Prod.ext
  · rfl
  · funext y
    apply congrArg some
    funext j
    let z := mix (P.outRow ab j) (labelsAt V k f.1 b)
    have e : σ j + (uOf V k f ab σ b j) = P.π z := by
      change σ j + (σ j + P.π z) = _
      rw [← add_assoc, zmod2_add_self, zero_add]
    change y.2 j (σ j) + T.out y.1 j (σ j + uOf V k f ab σ b j) z =
      y.2 j (σ j) + T.out y.1 j (σ j + uOf V k f ab σ b j)
        (lam P.π _ (σ j + uOf V k f ab σ b j) _)
    rw [e]
    exact congrArg (fun v => y.2 j (σ j) + T.out y.1 j (P.π z) v)
      (out_eq cfg rows solve V k f ab good hb hb' j).symm


/-- Simulator decision on every verification outcome. The sender-side pair decoder
is independent of the honest choice. Selection appears only in the observation. -/
def simDecision (cfg : SimConfig P) (T : P.Table) (V : View P)
    (k : P.Row → ZMod 2 → P.KeyCoins) (f : P.Flight4) (ab : P.OutSeed)
    (σ : P.Choice) (b : P.Row → ZMod 2) : PMF (Decision P) :=
  if formatsOk f.1 && passes V k f b then
    (𝒰 P.Choice).map (selectedDecision cfg T V k f ab σ b)
  else PMF.pure (none,fun _ => none)

/-- For a fixed adaptive response off the structural and rank events, honest and
simulated corrections and payload decoders have identical joint laws. Includes
malformed rows, empty passing sets and honest rejection. -/
theorem decisionLaw (cfg : SimConfig P) (rows : ∀ i, i ∈ cfg.rows) (solve : cfg.solve.Correct)
    (T : P.Table) (H : Hashes P) (G : P.BindTable) (d : BitVec P.wb)
    (k : P.Row → ZMod 2 → P.KeyCoins) (f : P.Flight4) (ab : P.OutSeed) (σ : P.Choice)
    (good : ¬ StatBad (T.viewAt f.1.1 (H.challenge (d,G f.1))) k f ab) :
    (𝒰 (P.Row → ZMod 2)).map (honestDecision T H G d k f ab σ) =
      (𝒰 (P.Row → ZMod 2)).bind (simDecision cfg T (T.viewAt f.1.1 (H.challenge (d,G f.1))) k f ab σ) := by
  let V := T.viewAt f.1.1 (H.challenge (d,G f.1))
  let dec := honestDecision T H G d k f ab σ
  let bad : Decision P := (none,fun _ => none)
  have reject (b : P.Row → ZMod 2) (h : (formatsOk f.1 && passes V k f b) = false) : dec b = bad :=
    rejectedDecision T H G d k f ab σ b h
  rw [← PMF.bind_pure_comp]
  by_cases fmt : formatsOk f.1 = true
  swap
  · apply congrArg (PMF.bind _)
    funext b
    change PMF.pure (dec b) = simDecision cfg T V k f ab σ b
    rw [reject b (by simp [fmt])]
    simp [simDecision,fmt,bad]
  by_cases empty : IsEmpty (passSet V k f)
  · apply congrArg (PMF.bind _)
    funext b
    have h : passes V k f b = false := by
      by_contra! hb
      exact empty.false ⟨b,Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simpa using hb⟩⟩
    change PMF.pure (dec b) = simDecision cfg T V k f ab σ b
    simp [simDecision,h,reject b (by simp [h]),bad]
  have : Nonempty (passSet V k f) := not_isEmpty_iff.mp empty
  let X := passSet V k f
  let A (b : P.Row → ZMod 2) := PMF.pure (dec b)
  let B (b : P.Row → ZMod 2) := (𝒰 P.Choice).map (selectedDecision cfg T V k f ab σ b)
  have point (b' : X) :
      (𝒰 X).map (fun b : X => dec b.val) = B b'.val := by
    have hb (b : X) : passes V k f b.val = true := (Finset.mem_filter.mp b.property).2
    unfold B
    rw [← corr_uniform cfg rows solve V k f ab σ good, PMF.map_comp]
    exact congrArg (fun g => (𝒰 X).map g) (funext fun b =>
      decode_eq cfg rows solve T H G d k f ab σ fmt V rfl good (hb b) (hb b'))
  have law : (𝒰 X).bind (fun b => A b.val) = (𝒰 X).bind (fun b => B b.val) := by
    simp_rw [← point]
    simp [A]
    rfl
  have : Nonempty (Finset.univ.filter (fun b => passes V k f b = true)) :=
    (inferInstance : Nonempty (passSet V k f))
  have lift := bind_ite_congr (passes V k f) A B (fun _ => PMF.pure bad) law
  convert lift using 1
  · apply congrArg (PMF.bind _)
    funext b
    change PMF.pure (dec b) = _
    cases hb : passes V k f b with
    | false => simp [reject b (by simp [hb])]
    | true => rfl
  · apply congrArg (PMF.bind _)
    funext b
    simp [simDecision,fmt,B,bad,V]

end QromOT.BatchOT.FS
