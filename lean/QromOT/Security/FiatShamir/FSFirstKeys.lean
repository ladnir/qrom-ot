import QromOT.Protocol.FiatShamirProtocol
import QromOT.Security.Sender.Key.Step
import QromOT.Security.Sender.Prog.Step1

/-! # The four-round first-message key switch
The reduction accepts the row setups and one public challenge key per row.
It knows the secret key of the selected branch only. It runs its continuation
on the entire programmed table; the FS challenge and its oracle entries are
never resampled.
-/
noncomputable section
namespace QromOT.BatchOT.FS
open QromOT.BatchOTq Cslib Cslib.Quantum CorruptSender CorruptSender.Proofs
open Cslib.Crypto.Protocols.UC Cslib.Crypto.Protocols.UC.Quantum
local notation "𝒰" => Cslib.Probability.PMF.uniformOfFintype
variable {P : Params}

/-- The same programmed table is used for coherent queries, honest checks and
decoding. The seed slices and output pads survive all first-key writes. -/
theorem viewAt_programFirst (T : P.Table) (n : FirstNonce P) (pk : P.Row → ZMod 2 → P.Key)
    (η : P.Salt) (ρ : P.Seed) :
    (programFirst T (firstFlight n) (firstPads n) pk).viewAt η ρ = T.viewAt η ρ := rfl

def nonceCoins (b : P.Row → ZMod 2) (kc : P.Row → P.KeyCoins)
    (n : FirstNonce P) (ρ : P.Seed) (ab : P.OutSeed) : RecvCoins P :=
  ⟨b,kc,fun i => (n i).2.2 (b i),fun i => (n i).2.1 (b i),ρ,ab⟩

theorem nonceFirst (hpad : ∀ x : P.Pad, x+x=0) (T : P.Table) (n : FirstNonce P)
    (b : P.Row → ZMod 2) (kc : P.Row → P.KeyCoins) (K : P.Row → P.Key)
    (ρ : P.Seed) (ab : P.OutSeed) :
    Receiver.flight1 (programFirst T (firstFlight n) (firstPads n) (FirstFlight.keysOf b kc T K))
      (nonceCoins b kc n ρ ab) = firstFlight n := by
  unfold nonceCoins
  rw [FirstFlight.flight1_eq_recvNonce,FirstFlight.programFirst_eq_writeCells,FirstFlight.recvNonce_program b kc hpad]

/-- Real first-message sampling equals programming an independent nonce with a
uniform opposite key. The continuation sees the same table and the same full
receiver state, so it can start querying before any packet is delivered. -/
theorem firstInputLaw [Nonempty P.Table] {α : Type} (hpad : ∀ x : P.Pad, x+x=0)
    (b : P.Row → ZMod 2) (kc : P.Row → P.KeyCoins) (ρ : P.Seed) (ab : P.OutSeed)
    (run : P.Table → RecvCoins P → PMF α) :
    ((𝒰 P.Table).bind fun T => (𝒰 (P.Row → P.Pad)).bind fun z =>
      (𝒰 (P.Row → P.Pad)).bind fun d => run T ⟨b,kc,z,d,ρ,ab⟩) =
    ((𝒰 P.Table).bind fun T => (𝒰 (FirstNonce P)).bind fun n =>
      (𝒰 (P.Row → P.Key)).bind fun K =>
        run (programFirst T (firstFlight n) (firstPads n) (FirstFlight.keysOf b kc T K))
          (nonceCoins b kc n ρ ab)) := by
  let obs (y : P.Table × (P.Row → P.Pad) × (P.Row → P.Pad) × FirstFlight.CellVals P) :=
    run y.1 ⟨b,kc,y.2.1,y.2.2.1,ρ,ab⟩
  have h := Cslib.Probability.PMF.uniformOfFintype_bind_bijective
    (FirstFlight.cellEquiv b kc hpad).bijective (k := obs) (fun _ => rfl)
  simp only [uniform_prod_bind,obs,FirstFlight.cellEquiv,Equiv.coe_fn_mk,PMF.bind_const] at h
  simpa only [FirstFlight.programFirst_eq_writeCells,nonceCoins] using h.symm

/-- Distinguishing context for the key game. The challenge contains no secret
witness. Raw choices, selected key coins, and auxiliary inputs can be mixed
outside this kernel before the environment begins its interaction. -/
def keyTest [Nonempty P.Table] {α : Type} (b : P.Row → ZMod 2) (kc : P.Row → P.KeyCoins)
    (ρ : P.Seed) (ab : P.OutSeed) (run : P.Table → RecvCoins P → PMF α)
    (a : Lattice.Challenge P) : PMF α :=
  (𝒰 P.Table).bind fun T₀ => (𝒰 (FirstNonce P)).bind fun n =>
    let T := withSetup T₀ (fun i => (a i).1)
    run (programFirst T (firstFlight n) (firstPads n) (FirstFlight.keysOf b kc T (fun i => (a i).2)))
      (nonceCoins b kc n ρ ab)

variable [Nonempty P.RowPub] [Nonempty P.Table]

/-- The uniform side of the existing batched key game reproduces the real input
law for the complete four-round continuation. -/
theorem keyTest_uniform {α : Type} (hpad : ∀ x : P.Pad, x+x=0)
    (b : P.Row → ZMod 2) (kc : P.Row → P.KeyCoins) (ρ : P.Seed) (ab : P.OutSeed)
    (run : P.Table → RecvCoins P → PMF α) :
    ((QromOT.BatchOTq.Sender.keyUniform P).eval.bind (keyTest b kc ρ ab run)) =
    ((𝒰 P.Table).bind fun T => (𝒰 (P.Row → P.Pad)).bind fun z =>
      (𝒰 (P.Row → P.Pad)).bind fun d => run T ⟨b,kc,z,d,ρ,ab⟩) := by
  rw [firstInputLaw hpad]
  simp only [QromOT.BatchOTq.Sender.keyUniform,ProbComp.eval_bind,ProbComp.eval_uniform,
    ProbComp.eval_pure,PMF.bind_bind,PMF.pure_bind,keyTest]
  conv_lhs => arg 2; ext A; rw [PMF.bind_comm]
  conv_lhs => arg 2; ext A; arg 2; ext T; rw [PMF.bind_comm]
  exact QromOT.BatchOTq.Sender.Key.uniform_withSetup (fun T : P.Table =>
    (𝒰 (FirstNonce P)).bind fun n => (𝒰 (P.Row → P.Key)).bind fun K =>
      run (programFirst T (firstFlight n) (firstPads n) (FirstFlight.keysOf b kc T K)) (nonceCoins b kc n ρ ab))


/-- Challenge the other branch and sample the selected branch as in the real receiver. -/
def challengeRun {α : Type} (keyS : ProbComp P.KeyCoins) (b : P.Row → ZMod 2)
    (ρ : P.Seed) (ab : P.OutSeed) (run : P.Table → RecvCoins P → PMF α)
    (a : Lattice.Challenge P) : PMF α :=
  (samplePi (ι := P.Row) keyS).eval.bind fun kc => keyTest b kc ρ ab run a

/-- The switched execution samples both branches' secret coins independently of
the raw choices. The table, nonce, and both public keys can be fixed before b. -/
def switchedRun {α : Type} (keyS : ProbComp P.KeyCoins) (b : P.Row → ZMod 2)
    (ρ : P.Seed) (ab : P.OutSeed) (run : P.Table → RecvCoins P → PMF α) : PMF α :=
  (𝒰 P.Table).bind fun T => (𝒰 (FirstNonce P)).bind fun n =>
    (samplePi (ι := P.Row × ZMod 2) keyS).eval.bind fun k =>
      let pk := fun i a => P.pubKey (T.setup i) (k (i,a))
      run (programFirst T (firstFlight n) (firstPads n) pk)
        (nonceCoins b (fun i => k (i,b i)) n ρ ab)

theorem challengeRun_uniform {α : Type} (hpad : ∀ x : P.Pad, x+x=0)
    (keyS : ProbComp P.KeyCoins) (b : P.Row → ZMod 2) (ρ : P.Seed) (ab : P.OutSeed)
    (run : P.Table → RecvCoins P → PMF α) :
    (QromOT.BatchOTq.Sender.keyUniform P).eval.bind (challengeRun keyS b ρ ab run) =
    ((samplePi (ι := P.Row) keyS).eval.bind fun kc => (𝒰 P.Table).bind fun T =>
      (𝒰 (P.Row → P.Pad)).bind fun z => (𝒰 (P.Row → P.Pad)).bind fun d =>
        run T ⟨b,kc,z,d,ρ,ab⟩) := by
  unfold challengeRun
  rw [PMF.bind_comm]
  exact congrArg (PMF.bind _) (funext fun kc => keyTest_uniform hpad b kc ρ ab run)

omit [Nonempty P.RowPub] [Nonempty P.Table] in
private theorem bothDraws {α : Type} (S : ProbComp P.KeyCoins) (b : P.Row → ZMod 2)
    (F : (P.Row × ZMod 2 → P.KeyCoins) → PMF α) :
    ((samplePi (ι := P.Row) S).eval.bind fun ko => (samplePi (ι := P.Row) S).eval.bind fun kc =>
      F ((branchEquiv b).symm (kc,ko))) = (samplePi (ι := P.Row × ZMod 2) S).eval.bind F := by
  rw [← samplePi_relabel S b F]
  apply congrArg (PMF.bind _)
  funext ko
  exact (samplePi_branch S b (fun kc => F ((branchEquiv b).symm (kc,ko)))).symm

/-- On real challenge keys the identical reduction runs the full switched-key
continuation. This equality includes all coherent calls of a continuation run on T. -/
theorem challengeRun_real {α : Type} (keyS : ProbComp P.KeyCoins)
    (b : P.Row → ZMod 2) (ρ : P.Seed) (ab : P.OutSeed) (run : P.Table → RecvCoins P → PMF α) :
    (QromOT.BatchOTq.Sender.keyReal P keyS).eval.bind (challengeRun keyS b ρ ab run) =
      switchedRun keyS b ρ ab run := by
  let F (T : P.Table) (n : FirstNonce P) (k : P.Row × ZMod 2 → P.KeyCoins) :=
    run (programFirst T (firstFlight n) (firstPads n) (fun i a => P.pubKey (T.setup i) (k (i,a))))
      (nonceCoins b (fun i => k (i,b i)) n ρ ab)
  have eqn (A : P.Row → P.RowPub) (T₀ : P.Table) (n : FirstNonce P)
      (ko kc : P.Row → P.KeyCoins) :
      let T := withSetup T₀ A
      run (programFirst T (firstFlight n) (firstPads n) (FirstFlight.keysOf b kc T (fun i => P.pubKey (A i) (ko i))))
        (nonceCoins b kc n ρ ab) = F T n ((branchEquiv b).symm (kc,ko)) := by
    dsimp only [F]
    have me : (fun i => (branchEquiv b).symm (kc,ko) (i,b i)) = kc := funext fun i => ite_eq_left rfl
    rw [me]
    congr 2
    funext i a
    by_cases h : a = b i <;> simp [FirstFlight.keysOf,branchEquiv,h,withSetup_setup]
  simp only [QromOT.BatchOTq.Sender.keyReal,ProbComp.eval_bind,ProbComp.eval_pure,
    ProbComp.eval_uniform,PMF.bind_bind,PMF.pure_bind,challengeRun,keyTest,eqn]
  conv_lhs => arg 2; ext A; arg 2; ext ko; rw [PMF.bind_comm]
  conv_lhs => arg 2; ext A; rw [PMF.bind_comm]
  conv_lhs => arg 2; ext A; arg 2; ext T; arg 2; ext ko; rw [PMF.bind_comm]
  conv_lhs => arg 2; ext A; arg 2; ext T; rw [PMF.bind_comm]
  simp only [bothDraws]
  exact QromOT.BatchOTq.Sender.Key.uniform_withSetup (fun T : P.Table =>
    (𝒰 (FirstNonce P)).bind fun n => (samplePi (ι := P.Row × ZMod 2) keyS).eval.bind (F T n))


section Endpoint
variable [Nonempty P.Seed] [Nonempty P.OutSeed] [Nonempty {Δ : P.L // P.π Δ = 1}]
    [Nonempty P.Salt] [Nonempty P.Offset] [Nonempty P.OutSalt]

/-- Supply the independent FS hash tables and the honest parties' remaining
coins to an initialization kernel, preserving the original protocol state type. -/
def fsInitWith (encS : ProbComp P.EncCoins)
    (world : (P.Row → ZMod 2) → (P.Table → RecvCoins P → PMF (State P)) → PMF (State P)) :
    PMF (State P) :=
  (𝒰 P.BindTable).bind fun G => (𝒰 (P.Flight1 → BitVec P.wb)).bind fun first =>
  (𝒰 (Digests P → P.Seed)).bind fun F => (𝒰 (P.Row → ZMod 2)).bind fun b =>
    world b (fun T c => (𝒰 P.Seed).bind fun ρ => (𝒰 P.OutSeed).bind fun ab =>
      (sendCoinsS P encS).eval.map fun s => {T,bind := G,H := ⟨first,F⟩,r := {c with ρ,ab},s})

def fsChallengeInit (encS : ProbComp P.EncCoins) (keyS : ProbComp P.KeyCoins)
    (a : Lattice.Challenge P) : PMF (State P) :=
  fsInitWith encS (fun b run => challengeRun keyS b (Classical.arbitrary _) (Classical.arbitrary _) run a)

def fsSwitchedInit (encS : ProbComp P.EncCoins) (keyS : ProbComp P.KeyCoins) : PMF (State P) :=
  fsInitWith encS (fun b run => switchedRun keyS b (Classical.arbitrary _) (Classical.arbitrary _) run)

/-- Distribution of the actual native FS machine at initialization, including all
private state, on a uniform public-key challenge. Every subsequent handler can
be shared verbatim between the two experiments. -/
theorem nativeInit_uniform (hpad : ∀ x : P.Pad, x+x=0) (encS : ProbComp P.EncCoins)
    (keyS : ProbComp P.KeyCoins) (κ : ℕ) (C : Finset (Fin 2)) :
    (QromOT.BatchOTq.Sender.keyUniform P).eval.bind (fsChallengeInit encS keyS) =
      ((protocol P encS keyS κ C).init.eval : PMF (State P)) := by
  unfold fsChallengeInit fsInitWith
  conv_lhs => rw [PMF.bind_comm]; arg 2; ext G; rw [PMF.bind_comm]; arg 2; ext first
              rw [PMF.bind_comm]; arg 2; ext F; rw [PMF.bind_comm]; arg 2; ext b
              rw [challengeRun_uniform hpad]
  simp only [protocol,RO.init,recvCoinsS,ProbComp.eval_bind,ProbComp.eval_uniform,ProbComp.eval_pure,
    PMF.bind_bind,PMF.pure_bind]
  conv_rhs => rw [PMF.bind_comm]; arg 2; ext G; rw [PMF.bind_comm]; arg 2; ext first
              rw [PMF.bind_comm]; arg 2; ext F; rw [PMF.bind_comm]; arg 2; ext b
              rw [PMF.bind_comm]
  rfl

/-- The same initialization kernel on real challenge keys gives the switched law. -/
theorem nativeInit_real (encS : ProbComp P.EncCoins) (keyS : ProbComp P.KeyCoins) :
    (QromOT.BatchOTq.Sender.keyReal P keyS).eval.bind (fsChallengeInit encS keyS) = fsSwitchedInit encS keyS := by
  unfold fsChallengeInit fsSwitchedInit fsInitWith
  conv_lhs => rw [PMF.bind_comm]; arg 2; ext G; rw [PMF.bind_comm]; arg 2; ext first
              rw [PMF.bind_comm]; arg 2; ext F; rw [PMF.bind_comm]; arg 2; ext b
              rw [challengeRun_real]

/-- Sample a native FS initial state from a single vector key-game challenge. -/
def challengeSampler (encS : ProbComp P.EncCoins) (keyS : ProbComp P.KeyCoins)
    (a : Lattice.Challenge P) : ProbComp (State P) := do
  let G ← ProbComp.uniform P.BindTable
  let first ← ProbComp.uniform (P.Flight1 → BitVec P.wb)
  let F ← ProbComp.uniform (Digests P → P.Seed)
  let b ← ProbComp.uniform (P.Row → ZMod 2)
  let kc ← samplePi keyS
  let T₀ ← ProbComp.uniform P.Table
  let n ← ProbComp.uniform (FirstNonce P)
  let T := withSetup T₀ (fun i => (a i).1)
  let T' := programFirst T (firstFlight n) (firstPads n) (FirstFlight.keysOf b kc T (fun i => (a i).2))
  let ρ ← ProbComp.uniform P.Seed
  let ab ← ProbComp.uniform P.OutSeed
  let s ← sendCoinsS P encS
  return {T := T',bind := G,H := ⟨first,F⟩,r := nonceCoins b kc n ρ ab,s}

omit [Nonempty P.RowPub] in
theorem challengeSampler_eval (encS : ProbComp P.EncCoins) (keyS : ProbComp P.KeyCoins)
    (a : Lattice.Challenge P) : (challengeSampler encS keyS a).eval = fsChallengeInit encS keyS a := by
  simp only [challengeSampler,fsChallengeInit,fsInitWith,challengeRun,keyTest,
    ProbComp.eval_bind,ProbComp.eval_pure,ProbComp.eval_uniform]
  rfl

/-- Initializing from a uniform challenge and from a real challenge gives the
real and switched machines, respectively, with one common sampling algorithm. -/
theorem nativeSamplerEndpoints (hpad : ∀ x : P.Pad, x+x=0) (encS : ProbComp P.EncCoins)
    (keyS : ProbComp P.KeyCoins) (κ : ℕ) (C : Finset (Fin 2)) :
    ((QromOT.BatchOTq.Sender.keyUniform P >>= challengeSampler encS keyS).eval =
      ((protocol P encS keyS κ C).init.eval : PMF (State P))) ∧
    ((QromOT.BatchOTq.Sender.keyReal P keyS >>= challengeSampler encS keyS).eval =
      fsSwitchedInit encS keyS) := by
  simp only [ProbComp.eval_bind,challengeSampler_eval]
  exact ⟨nativeInit_uniform hpad encS keyS κ C,nativeInit_real encS keyS⟩
end Endpoint

end QromOT.BatchOT.FS
