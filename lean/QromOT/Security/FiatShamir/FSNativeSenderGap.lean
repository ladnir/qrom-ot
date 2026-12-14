import QromOT.Security.FiatShamir.FSCommonPrefix

/-! # The switched-key sender experiment

With the nonce, both branch keys and tables fixed, the entire live execution
has one common prefix. Its exact first-response distribution pays for the
difference between the two continuations. -/
noncomputable section
namespace QromOT.BatchOT.FS
open QromOT.BatchOTq Cslib Cslib.Quantum CorruptSender
open Cslib.Crypto.Protocols.UC Cslib.Crypto.Protocols.UC.Quantum
open scoped Classical BigOperators
local notation "𝒰" => Cslib.Probability.PMF.uniformOfFintype
variable {P : Params}

def fixedSim (T : P.Table) (G : P.BindTable) (H : Hashes P) (n : FirstNonce P)
    (k : P.Row × ZMod 2 → P.KeyCoins) : SenderSim.Private P :=
  { T := SenderSim.programmed n k T, G, H, first := firstFlight n, k := Function.curry k }

def fixedReal (S : SenderSim.Private P) (n : FirstNonce P) (unused : P.Seed) (sc : SendCoins P)
    (ab : P.OutSeed) (b : P.Row → ZMod 2) : State P :=
  { T := S.T, bind := S.G, H := S.H, s := sc,
    r := nonceCoins b (fun i => S.k i (b i)) n unused ab }

theorem keys_programmed (hpad : ∀ x : P.Pad, x+x=0) (T : P.Table)
    (k : P.Row × ZMod 2 → P.KeyCoins) (n : FirstNonce P) (b : P.Row → ZMod 2)
    (ρ : P.Seed) (ab : P.OutSeed) :
    Receiver.flight1 (SenderSim.programmed n k T)
      (nonceCoins b (fun i => k (i,b i)) n ρ ab) = firstFlight n := by
  let K := fun i => P.pubKey (T.setup i) (k (i,b i + 1))
  have h : Proofs.FirstFlight.keysOf b (fun i => k (i,b i)) T K = fun i a => P.pubKey (T.setup i) (k (i,a)) := by
    funext i a
    unfold Proofs.FirstFlight.keysOf K
    dsimp only
    fin_cases a <;> generalize b i = v <;> fin_cases v <;> rfl
  simpa only [h,SenderSim.programmed] using nonceFirst hpad T n b (fun i => k (i,b i)) K ρ ab

def observe {W Ref : Type} [Wires W] [Fintype Ref] [DecidableEq Ref]
    (ψ : DeviceState (Wires.card (W ⊕ Empty)) Ref Unit)
    (Z : ProbOracleComp (ClosedPorts (W ⊕ Empty)) Bool) : PMF Bool :=
  (ProbOracleComp.runWith (closedHandler (W ⊕ Empty)) Z ψ).map Prod.fst

private theorem observe_bind {W Ref X : Type} [Wires W] [Fintype Ref] [DecidableEq Ref]
    (ψ : DeviceState (Wires.card (W ⊕ Empty)) Ref Unit)
    (Z : ProbOracleComp (ClosedPorts (W ⊕ Empty)) X) (f : X → ProbOracleComp (ClosedPorts (W ⊕ Empty)) Bool) :
    observe (W := W) ψ (Z >>= f) = (ProbOracleComp.runWith (closedHandler (W ⊕ Empty)) Z ψ).bind
      (fun x => observe (W := W) x.2 (f x.1)) := by
  simp only [observe,ProbOracleComp.runWith_bind,PMF.map_bind]

variable [Nonempty P.Table] [Nonempty P.Seed] [Nonempty P.OutSeed]
    [Nonempty {Δ : P.L // P.π Δ = 1}] [Nonempty P.Salt] [Nonempty P.Offset] [Nonempty P.OutSalt]

def realBit {W Ref : Type} [Wires W] [Fintype Ref] [DecidableEq Ref]
    (encS : ProbComp P.EncCoins) (keyS : ProbComp P.KeyCoins) (κ : ℕ)
    (Z : ProbOracleComp (QPorts W (CutLend P) (CutReply P)) Bool)
    (ψ : DeviceState (Wires.card (W ⊕ Empty)) Ref Unit) (st : State P) : PMF Bool :=
  observe (W := W) ψ (Prod.fst <$> ((protocol P encS keyS κ {0}).host W).runFrom Z st)

def idealBit {W Ref : Type} [Wires W] [Fintype Ref] [DecidableEq Ref]
    (cfg : SimConfig P) (keyS : ProbComp P.KeyCoins)
    (Z : ProbOracleComp (QPorts W (CutLend P) (CutReply P)) Bool)
    (ψ : DeviceState (Wires.card (W ⊕ Empty)) Ref Unit) (S : SenderSim.Private P) : PMF Bool :=
  observe (W := W) ψ (Prod.fst <$> ((SenderSim.flat keyS cfg).host W).runFrom Z (S,{}))

omit [Nonempty P.Table] [Nonempty P.Seed] [Nonempty {Δ : P.L // P.π Δ = 1}]
    [Nonempty P.Salt] [Nonempty P.Offset] [Nonempty P.OutSalt] in
private theorem pointGap {W Ref : Type} [Wires W] [Fintype Ref] [DecidableEq Ref]
    (cfg : SimConfig P) (rows : ∀ i, i ∈ cfg.rows) (solve : cfg.solve.Correct)
    (S : SenderSim.Private P) (n : FirstNonce P) (unused : P.Seed) (sc : SendCoins P)
    (e : Breakpoint.Exit (QPorts W (CutLend P) (CutReply P)) Bool (Prefix.Pending P)
      (BitVec P.wb × P.Flight4)) (ψ : DeviceState (Wires.card (W ⊕ Empty)) Ref Unit) :
    let obs := observe (W := W) ψ
    let real := (𝒰 P.OutSeed).bind fun ab => (𝒰 (P.Row → ZMod 2)).bind fun b =>
      obs (Prefix.finish S.T S.G S.H S.first (fun d f σ =>
        pure (Tail.responseDecision (fixedReal S n unused sc ab b) d f σ)) e)
    let sim := obs (Prefix.finish S.T S.G S.H S.first (fun d f σ =>
      SenderSim.project σ <$> SenderSim.draw cfg S d f) e)
    |(real true).toReal - (sim true).toReal| ≤
      fullScore S.T (fun _ => S.k) (fun L => S.H.challenge (S.H.first S.first,S.G L)) (Prefix.record e) := by
  have nn (f : Option P.Flight4) : 0 ≤ fullScore S.T (fun _ => S.k)
      (fun L => S.H.challenge (S.H.first S.first,S.G L)) f := by
    cases f with
    | none => rfl
    | some f =>
      simp only [fullScore]
      split
      · norm_num
      · exact Finset.expect_nonneg fun _ _ => by positivity
  cases e with
  | done v t => simp [Prefix.finish,Prefix.record,Breakpoint.exitValue,fullScore]
  | pending l q next t =>
    rcases l with ⟨d,f⟩
    rcases q with i | op | ⟨p,e⟩
    · simpa [Prefix.finish,Prefix.record,Breakpoint.exitValue] using nn (some f)
    · simpa [Prefix.finish,Prefix.record,Breakpoint.exitValue] using nn (some f)
    rcases p with idx | q
    · simpa [Prefix.finish,Prefix.record,Breakpoint.exitValue] using nn (some f)
    cases hc : t.choice with
    | none => simpa [Prefix.finish,hc,Prefix.record,Breakpoint.exitValue] using nn (some f)
    | some σ =>
      let test (a : Decision P) := observe (W := W) ψ (Tail.afterCheck S.T S.G S.H (Prefix.reply S.first t) f a next)
      have he := decisionGap cfg rows solve S.T S.H S.G (S.H.first S.first) (fun _ => S.k) f σ test
      have law := congrArg (fun μ : PMF (Decision P) => μ.bind test) (SenderSim.draw_law cfg S (S.H.first S.first) f σ)
      simp only [PMF.bind_map,PMF.bind_bind] at law he
      simp only [Prefix.finish,hc,ProbOracleComp.sample_pure,pure_bind,ProbOracleComp.sample_map,bind_map_left,
        observe,ProbOracleComp.runWith_sample_bind,PMF.map_bind]
      exact (law ▸ he)

/-- Entire switched real execution versus the ideal simulator at fixed public
tables, nonce and branch keys. The expectation includes arbitrary adaptive
callers, withheld responses, and the caller's final Boolean observation. -/
theorem fixedGap {W Ref : Type} [Wires W] [Fintype Ref] [DecidableEq Ref]
    (hpad : ∀ x : P.Pad, x+x=0)
    (encS : ProbComp P.EncCoins) (keyS : ProbComp P.KeyCoins) (κ : ℕ)
    (cfg : SimConfig P) (rows : ∀ i, i ∈ cfg.rows) (solve : cfg.solve.Correct)
    (T : P.Table) (G : P.BindTable) (H : Hashes P) (n : FirstNonce P)
    (k : P.Row × ZMod 2 → P.KeyCoins) (unused : P.Seed) (sc : SendCoins P)
    (aux : RecvCoins P) (Z : ProbOracleComp (QPorts W (CutLend P) (CutReply P)) Bool)
    (ψ : DeviceState (Wires.card (W ⊕ Empty)) Ref Unit) :
    let S := fixedSim T G H n k
    let r := (𝒰 P.OutSeed).bind fun ab => (𝒰 (P.Row → ZMod 2)).bind fun b =>
      realBit encS keyS κ Z ψ (fixedReal S n unused sc ab b)
    let i := idealBit cfg keyS Z ψ S
    |(r true).toReal - (i true).toReal| ≤ ∑ f,
      (responseLaw (initialRest S.T H aux sc) (some S.first) Z ψ G f).toReal *
        fullScore S.T (fun _ => S.k) (fun L => H.challenge (H.first S.first,G L)) f := by
  intro S r i
  let preRun := Breakpoint.runUntil ((Prefix.machine S.T G H S.first).host W) (Prefix.stop (H.first S.first)) Z {}
  let μ := ProbOracleComp.runWith (closedHandler (W ⊕ Empty)) preRun ψ
  let rr ab b := Prefix.finish (W := W) S.T G H S.first (fun d f σ =>
    pure (Tail.responseDecision (fixedReal S n unused sc ab b) d f σ))
  let ii := Prefix.finish (W := W) S.T G H S.first (fun d f σ =>
    SenderSim.project σ <$> SenderSim.draw cfg S d f)
  have hreal ab b : realBit encS keyS κ Z ψ (fixedReal S n unused sc ab b) =
      μ.bind fun x => observe (W := W) x.2 (rr ab b x.1) := by
    let st := fixedReal S n unused sc ab b
    have e := Prefix.real_run encS keyS κ st S.first (keys_programmed hpad T k n b unused ab) Z {}
    exact (congrArg (observe (W := W) ψ) e).trans (observe_bind ψ preRun (rr ab b))
  have hideal : i = μ.bind fun x => observe (W := W) x.2 (ii x.1) := by
    have e := Prefix.ideal_run cfg keyS S Z {}
    exact (congrArg (observe (W := W) ψ) e).trans (observe_bind ψ preRun ii)
  have rr_eq : r = μ.bind fun x => (𝒰 P.OutSeed).bind fun ab => (𝒰 (P.Row → ZMod 2)).bind fun b =>
      observe (W := W) x.2 (rr ab b x.1) := by
    dsimp only [r]
    simp_rw [hreal]
    conv_lhs => arg 2; ext ab; rw [PMF.bind_comm]
    rw [PMF.bind_comm]
  have law : μ.map (fun x => Prefix.record x.1) = responseLaw (initialRest S.T H aux sc) (some S.first) Z ψ G :=
    Prefix.record_law S.T H G aux sc S.first Z ψ
  rw [rr_eq,hideal,← law]
  apply responseMixture
  · intro f
    cases f with
    | none => rfl
    | some f =>
      simp only [fullScore]
      split
      · norm_num
      · exact Finset.expect_nonneg fun _ _ => by positivity
  · intro x
    exact pointGap cfg rows solve S n unused sc x.1 x.2

end QromOT.BatchOT.FS
