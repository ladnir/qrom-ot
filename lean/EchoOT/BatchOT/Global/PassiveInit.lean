import EchoOT.BatchOT.FSPassiveAdapter
import EchoOT.BatchOT.Global.PassiveView
import EchoOT.BatchOT.Global.ReceiverSessionLaw
import EchoOT.BatchOTq.Passive.SimP.Ideal

/-! # Exact joint sampling law of the ideal passive FS transcript -/
noncomputable section
namespace EchoOT.BatchOT.Global.PassiveView
open Cslib Cslib.Quantum Cslib.Crypto.Protocols.UC Cslib.Crypto.Protocols.UC.Quantum
open EchoOT.BatchOT EchoOT.BatchOT.Passive EchoOT.BatchOTq EchoOT.BatchOTq.Passive
open Compact Receiver.Rows FixedTables Programmable ReceiverSessionLaw SimP
set_option maxHeartbeats 2500000
local notation "𝒰" => Cslib.Probability.PMF.uniformOfFintype
variable {P : Params} [Nonempty P.Table] [Nonempty P.Seed] [Nonempty P.OutSeed]
  [Nonempty {Δ : P.L // P.π Δ = 1}] [Nonempty P.Salt] [Nonempty P.Offset] [Nonempty P.OutSalt]
variable {α : Type}

def raw (encS : ProbComp P.EncCoins) (H : RowHiding P) (κ : ℕ) :=
  ((FS.PassiveExchange.adapter (P := P)).liftRight (LP P)
    (partySpec 2 (BatchInput P) (OTOutput P.Output))).comp (SimP.WidP P encS H κ)

def initial (H : RowHiding P) (T : Tables P) (c : PassiveCoins H) :=
  (FS.PassiveExchange.Cache.fresh (⟨T.first,T.challenge⟩ : FS.Hashes P),
    SimSt.start ((view H c T c.ρ).withTables T.main T.bind),({} : BatchState P))

private theorem innerInit (encS : ProbComp P.EncCoins) (H : RowHiding P)
    (f : SimSt P → PMF α) :
    (simInit P encS H).eval.bind f =
      (𝒰 P.Table).bind fun t => (𝒰 P.BindTable).bind fun g => (passiveCoins encS H).eval.bind fun c =>
        f (SimSt.start (viewOf H t g c.n c.ρ c.ab c.sc c.tl c.W)) := by
  simp only [simInit,passiveCoins,ProbComp.eval_bind,ProbComp.eval_pure,ProbComp.eval_uniform,
    PMF.bind_bind,PMF.pure_bind]

/-- Initialization of the literal composed local machine, for arbitrary
continuations that may inspect all tables, coins represented in its state,
and the ideal OT. -/
theorem raw_init (encS : ProbComp P.EncCoins) (H : RowHiding P) (κ : ℕ)
    (f : FS.PassiveExchange.Cache P × SimSt P × BatchState P → PMF α) :
    (raw encS H κ).init.eval.bind f =
      (single P).bind fun t => (passiveCoins encS H).eval.bind fun c => f (initial H t c) := by
  let inner : ProbComp (SimSt P × BatchState P) := do
    let ot ← pure ({} : BatchState P)
    let s ← simInit P encS H
    pure (s,ot)
  change ((inner >>= fun i => (FS.PassiveExchange.adapter (P := P)).init >>= fun a =>
    pure (a,i)) : ProbComp _).eval.bind f = _
  simp only [inner,ProbComp.eval_bind,ProbComp.eval_pure,PMF.bind_bind,PMF.pure_bind]
  rw [innerInit]
  simp only [FS.PassiveExchange.adapter,single,ProbComp.eval_bind,ProbComp.eval_pure,ProbComp.eval_uniform,
    PMF.bind_bind,PMF.pure_bind]
  apply congrArg (PMF.bind _); funext t
  apply congrArg (PMF.bind _); funext g
  rw [PMF.bind_comm (passiveCoins encS H).eval (𝒰 (P.Flight1 → BitVec P.wb))]
  apply congrArg (PMF.bind _); funext first
  rw [PMF.bind_comm (passiveCoins encS H).eval (𝒰 (FS.Digests P → P.Seed))]
  rfl

omit [Nonempty P.Table] in
private theorem refresh (encS : ProbComp P.EncCoins) (H : RowHiding P) (k : PassiveCoins H → PMF α) :
    (passiveCoins encS H).eval.bind k =
      (passiveCoins encS H).eval.bind fun c => (𝒰 P.Seed).bind fun r => k {c with ρ := r} := by
  simp only [passiveCoins,ProbComp.eval_bind,ProbComp.eval_pure,ProbComp.eval_uniform,
    PMF.bind_bind,PMF.pure_bind,PMF.bind_const]
  apply congrArg (PMF.bind _); funext n
  rw [PMF.bind_comm (𝒰 P.Seed) (𝒰 P.OutSeed)]
  apply congrArg (PMF.bind _); funext ab
  rw [PMF.bind_comm (𝒰 P.Seed) (sendCoinsS P encS).eval]
  apply congrArg (PMF.bind _); funext sc
  rw [PMF.bind_comm (𝒰 P.Seed) (𝒰 (P.Row → ZMod 2 → H.Tail))]
  apply congrArg (PMF.bind _); funext tl
  rw [PMF.bind_comm (𝒰 P.Seed) (𝒰 (P.Check → ZMod 2 → ZMod 2))]

def conditioned (H : RowHiding P) (T : Tables P) (c : PassiveCoins H) : Tables P :=
  {T with challenge := Function.update T.challenge (address H c T) c.ρ}

/-- The complete target bank and usable four-round transcript have the same
law under canonical public challenge lookup and under the local simulator's
conditional challenge generation. -/
theorem joint_law (encS : ProbComp P.EncCoins) (H : RowHiding P)
    (f : Tables P → Compact.PassiveView P → PMF α) :
    (single P).bind (fun t => (passiveCoins encS H).eval.bind fun c =>
      f t (view H c t (t.challenge (address H c t)))) =
    (single P).bind fun t => (passiveCoins encS H).eval.bind fun c =>
      f (conditioned H t c) (view H c t c.ρ) := by
  simp only [single,PMF.bind_bind,PMF.pure_bind]
  apply congrArg (PMF.bind _); funext m
  apply congrArg (PMF.bind _); funext g
  apply congrArg (PMF.bind _); funext first
  conv_rhs => arg 2; ext b; rw [refresh]
  rw [PMF.bind_comm (𝒰 (FS.Digests P → P.Seed)) (passiveCoins encS H).eval]
  conv_rhs => rw [PMF.bind_comm (𝒰 (FS.Digests P → P.Seed)) (passiveCoins encS H).eval]
  apply congrArg (PMF.bind _); funext c
  let t : Tables P := ⟨m,g,first,fun _ => c.ρ⟩
  exact challenge_law H c t (fun b v => f ⟨m,g,first,b⟩ v)

end EchoOT.BatchOT.Global.PassiveView
