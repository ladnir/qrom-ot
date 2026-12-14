module

public import QromOT.Security.FiatShamir.NativeFSRank
public import CslibFrontier.Crypto.Protocols.UC.Linking

/-! # Deferring private receiver coins in the switched-key first-check experiment

Once the first message is supplied by the key-switch hybrid, the prefix does
not inspect the receiver's private coins. The observation retains the caller's
output, its quantum register, and the full first response, including its tags.
-/
@[expose] public noncomputable section
namespace QromOT.BatchOT.FS

open QromOT.BatchOTq Cslib Cslib.Quantum
open Cslib.Crypto.Protocols.UC Cslib.Crypto.Protocols.UC.Quantum
variable {P : Params}

/-- Replace receiver coins in phases reachable before the first check. -/
def prefixCoins (r : RecvCoins P) (st : State P) : State P :=
  match st.receiver with
  | .start | .checking _ => {st with r}
  | _ => st

def mapCoins (r : RecvCoins P) (s : P.BindTable × CutRest P) : P.BindTable × CutRest P :=
  (s.1,s.2.map (prefixCoins r) id)

private theorem party_coins (r : RecvCoins P) (st : State P) (i : Fin 2) (x : BatchInput P) :
    party {0} i x (prefixCoins r st) =
      Prod.map id (prefixCoins r) (party {0} i x st) := by
  rcases st with ⟨T,h,H,old,s,c,m,phase,send,b,fs,fr⟩
  cases phase <;> fin_cases i <;> cases x <;> simp [party, prefixCoins]
  all_goals split <;> rfl

theorem check_coins (r : RecvCoins P) (st : State P) (q : Query P) :
    checkAtCall (prefixCoins r st) q = checkAtCall st q := by
  rcases st with ⟨T,h,H,old,s,c,m,phase,send,b,fs,fr⟩
  cases phase <;> cases q <;> rfl

private theorem keys_coins (r : RecvCoins P) (st : State P) (K : P.Flight1) (q : Query P) :
    keyDelivery (prefixCoins r st) (some K) q =
      (keyDelivery st (some K) q).map (Prod.map id (prefixCoins r)) := by
  rcases st with ⟨T,h,H,old,s,c,m,phase,send,b,fs,fr⟩
  cases phase <;> cases q <;> first | rfl | (rename_i i; fin_cases i <;> rfl)

private theorem recv_coins (r : RecvCoins P) (st : State P) (start : Bool)
    (early : eligibleCheck st = none) (noKeys : start = true → st.receiver ≠ .start) :
    receiverStep start (prefixCoins r st) =
      Prod.map id (prefixCoins r) (receiverStep start st) := by
  rcases st with ⟨T,h,H,old,s,c,m,phase,send,b,fs,fr⟩
  cases phase <;> cases start <;> cases fs <;> try cases ‹Message P›
  all_goals first | rfl | simp_all [eligibleCheck, receiverStep, prefixCoins]
  all_goals repeat' split <;> simp_all [prefixCoins]


private theorem beforeNetworkCoins (r : RecvCoins P) (st : State P) (q : Query P) (K : P.Flight1)
    (early : checkAtCall st q = none) (key : keyDelivery st (some K) q = none) :
    network {0} q (prefixCoins r st) =
      Prod.map id (prefixCoins r) <$> network {0} q st := by
  cases q with
  | deliver i =>
    fin_cases i
    · rfl
    · simp only [checkAtCall] at early
      have ns : st.receiver ≠ .start := by
        intro h
        simp [keyDelivery,h] at key
      simpa [network] using recv_coins r st true early (fun _ => ns)
  | inject i m =>
    fin_cases i
    · simp only [checkAtCall] at early
      have hc : {prefixCoins r st with fromSender := some m} =
          prefixCoins r {st with fromSender := some m} := by
        cases h : st.receiver <;> simp [prefixCoins,h]
      simp [network,hc,recv_coins r _ false early]
    · rfl
  | read i =>
    cases h : st.receiver <;> fin_cases i <;> simp [network,prefixCoins,h]
  | main | bind | first | challenge =>
    rcases st with ⟨T,h,H,old,s,c,m,phase,send,b,fs,fr⟩
    cases phase <;> rfl

private theorem prefixBind (r : RecvCoins P) (st : State P) (G : P.BindTable) :
    prefixCoins r {st with bind := G} = {prefixCoins r st with bind := G} := by
  cases h : st.receiver <;> simp [prefixCoins,h]

private theorem cutHandleCoins (r : RecvCoins P) (st₀ : State P) (K : P.Flight1)
    (port : CutPort P) (s : P.BindTable × CutRest P) :
    ((cutMachine st₀ (some K)).handle port).run (mapCoins r s) =
      Prod.map id (mapCoins r) <$> ((cutMachine st₀ (some K)).handle port).run s := by
  rcases s with ⟨G, live | f⟩
  · rcases port with ⟨i,x⟩ | q
    · simp [cutMachine,StateT.run,mapCoins,party_coins]
      rfl
    · simp only [cutMachine,mapCoins,Sum.map_inl,StateT.run,check_coins,keys_coins]
      cases h : checkAtCall live q with
      | some hit => rfl
      | none =>
        cases k : keyDelivery live (some K) q with
        | some reply => rfl
        | none =>
          have e : checkAtCall {live with bind := G} q = none := by
            cases q <;> first | rfl | (rename_i i; fin_cases i <;> exact h) | exact h
          have k' : keyDelivery {live with bind := G} (some K) q = none := by
            cases q <;> first | rfl | (rename_i i; fin_cases i <;> cases hh : live.receiver <;> simp_all [keyDelivery])
          simp only [Option.map_none, ← prefixBind, beforeNetworkCoins r _ q K e k']
          erw [Functor.map_map, Functor.map_map]
          apply congrArg (fun f => f <$> network {0} q {live with bind := G})
          funext a
          cases a with | mk y st =>
            rcases live with ⟨_,_,_,_,_,_,_,p₁,_,_,_,_⟩
            rcases st with ⟨_,_,_,_,_,_,_,p₂,_,_,_,_⟩
            cases p₁ <;> cases p₂ <;> rfl
  · cases port <;> rfl


/-- The native host preserves a replacement of the unused private receiver coins. -/
theorem cutHandlerCoins {W : Type} (r : RecvCoins P) (st₀ : State P) (K : P.Flight1)
    (q : ℕ ⊕ (QOp W ⊕ (Σ p : CutPort P, CutLend P p ↪ W))) (s : P.BindTable × CutRest P) :
    (((cutMachine st₀ (some K)).host W).handler q).run (mapCoins r s) =
      Prod.map id (mapCoins r) <$> (((cutMachine st₀ (some K)).host W).handler q).run s := by
  rcases q with n | op | ⟨port,l⟩
  · change (StateT.lift (ProbOracleComp.sample (ProbComp.unifFin n))).run _ = _ <$> (StateT.lift (ProbOracleComp.sample (ProbComp.unifFin n))).run _
    simp only [StateT.run_lift, bind_pure_comp]
    rfl
  · erw [QMachine.host_handle_inl, QMachine.host_handle_inl, Functor.map_map]
    rfl
  · erw [QMachine.host_handle_inr, QMachine.host_handle_inr, cutHandleCoins,
      ProbOracleComp.simulate_map]
    rfl

private theorem cutRunCoins {W α : Type} (r : RecvCoins P) (st₀ : State P) (K : P.Flight1)
    (Z : ProbOracleComp (QPorts W (CutLend P) (CutReply P)) α)
    (s : P.BindTable × CutRest P) :
    ((cutMachine st₀ (some K)).host W).runFrom Z (mapCoins r s) =
      Prod.map id (mapCoins r) <$> ((cutMachine st₀ (some K)).host W).runFrom Z s := by
  refine Machine.runFrom_map_state ((cutMachine st₀ (some K)).host W) ((cutMachine st₀ (some K)).host W) (mapCoins r) ?_ Z s
  exact fun q s => cutHandlerCoins r st₀ K (.inr q) s

/-- With a supplied first key message, every native caller has exactly the same
joint observation for every choice of private receiver coins. The continuation
keeps the caller's output, its quantum state and the complete response (or none).
The binding, challenge, main and first-hash tables are identical on both sides. -/
theorem deferReceiverCoins {W α β : Type} (T : P.Table) (H : Hashes P) (G : P.BindTable)
    (r r' : RecvCoins P) (s : SendCoins P) (K : P.Flight1)
    (Z : ProbOracleComp (QPorts W (CutLend P) (CutReply P)) α)
    (k : α → Option P.Flight4 → ProbOracleComp (ClosedPorts (W ⊕ Empty)) β) :
    let run (c : RecvCoins P) :=
      let st := initialRest T H c s
      ((cutMachine st (some K)).host W).runFrom Z (G,.inl st) >>=
        fun x => k x.1 (fullResponse x.2.2)
    run r' = run r := by
  dsimp only
  let st := initialRest T H r s
  change (((cutMachine st (some K)).host W).runFrom Z (mapCoins r' (G,Sum.inl st)) >>= _) = _
  erw [cutRunCoins, bind_map_left]
  apply bind_congr
  rintro ⟨a,G',z⟩
  cases z <;> rfl

end QromOT.BatchOT.FS
