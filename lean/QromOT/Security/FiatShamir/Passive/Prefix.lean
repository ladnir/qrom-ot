import QromOT.Protocol.FiatShamirCorrect
import QromOT.Security.FiatShamir.Receiver.Cases
import QromOT.Security.Passive.World

/-! # Preparing the honest interactive prefix before the first FS oracle query

The first four interactive deliveries require no OT inputs. A passive adapter
can keep their replies private and present the original four-round schedule.
Sampling the challenge table conditioned on this private transcript fixes its
value before the caller obtains any access to it. -/
noncomputable section
namespace QromOT.BatchOT.FS.PassiveExchange
open QromOT.BatchOTq Cslib Cslib.Quantum
open QromOT.BatchOTq.Passive (W0PState w0pNetC)

variable {P : Params}

structure Prefix (P : Params) where
  keys : P.Flight1
  digest : BitVec P.wb
  challenge : P.Seed
  reply : P.Flight4

def transcript (T : P.Table) (G : P.BindTable) (r : RecvCoins P) (s : SendCoins P) : Prefix P :=
  let K := Receiver.flight1 T r
  let L := Sender.packet T s K
  ⟨K,G L,r.ρ,(L,Sender.tags T s r.ρ)⟩

def conditioned (first : P.Flight1 → BitVec P.wb) (C : Digests P → P.Seed) (p : Prefix P) : Hashes P :=
  ⟨first, Function.update C (first p.keys,p.digest) p.challenge⟩

/-- Private deliveries of keys, packet digest, challenge, and response. -/
def fetch {m : Type → Type} [Monad m] (deliver : Fin 2 → m (NetR P)) : m (Option (Prefix P)) := do
  let some (.f1 k) ← deliver 1 | return none
  let some (.f2 h) ← deliver 0 | return none
  let some (.f3 ρ) ← deliver 1 | return none
  let some (.f4 l) ← deliver 0 | return none
  return some ⟨k,h,ρ,l⟩

def initial (T : P.Table) (G : P.BindTable) (r : RecvCoins P) (s : SendCoins P)
    (σ : Option P.Choice) (m : Option P.Pairs) : W0PState P :=
  ⟨{ RState.init r with σ := σ },{ SState.init s with msgs := m },T,G⟩

def prepared (T : P.Table) (G : P.BindTable) (r : RecvCoins P) (s : SendCoins P)
    (σ : Option P.Choice) (m : Option P.Pairs) : W0PState P :=
  let p := transcript T G r s
  ⟨{ RState.init r with σ := σ, phase := .wait4 p.digest, out := some (.f3 r.ρ) },
   { SState.init s with msgs := m, phase := .wait5 (p.reply,Sender.delta T s r.ρ), out := some (.f4 p.reply) },T,G⟩

theorem fetch_honest (T : P.Table) (G : P.BindTable) (r : RecvCoins P) (s : SendCoins P)
    (σ : Option P.Choice) (m : Option P.Pairs) :
    (fetch (m := StateM (W0PState P)) (fun i => w0pNetC (.deliver i))).run (initial T G r s σ m) =
      (some (transcript T G r s),prepared T G r s σ m) := rfl

abbrev tableLaw [Nonempty P.Seed] := Cslib.Probability.PMF.uniformOfFintype (Digests P → P.Seed)

/-- Equality of the joint laws, including the entire challenge oracle. The
continuation receives the effective challenge in the receiver's private coins
and can use it, both parties' coins, and the whole oracle for the rest of the run. -/
theorem initialLaw [Nonempty P.Seed] [Nonempty P.OutSeed] {α : Type}
    (T : P.Table) (G : P.BindTable) (first : P.Flight1 → BitVec P.wb) (s : SendCoins P)
    (keyS : ProbComp P.KeyCoins) (next : Hashes P → RecvCoins P → PMF α) :
    (recvCoinsS P keyS).eval.bind (fun r => (tableLaw (P := P)).bind fun C =>
      let H : Hashes P := ⟨first,C⟩
      let K := Receiver.flight1 T r
      next H { r with ρ := seed H G K (Sender.packet T s K) }) =
    (recvCoinsS P keyS).eval.bind (fun r => (tableLaw (P := P)).bind fun C =>
      next (conditioned first C (transcript T G r s)) r) := by
  simp only [recvCoinsS, ProbComp.eval_bind, ProbComp.eval_pure, ProbComp.eval_uniform,
    PMF.bind_bind,PMF.pure_bind]
  refine congrArg _ (funext fun b => ?_)
  refine congrArg _ (funext fun k => ?_)
  refine congrArg _ (funext fun z => ?_)
  refine congrArg _ (funext fun d => ?_)
  conv_lhs => rw [PMF.bind_comm]
  conv_rhs => rw [PMF.bind_comm]
  refine congrArg _ (funext fun ab => ?_)
  let rr (ρ : P.Seed) : RecvCoins P := ⟨b,k,z,d,ρ,ab⟩
  let K := Receiver.flight1 T (rr (Classical.choice inferInstance))
  let x := (first K,G (Sender.packet T s K))
  change (Cslib.Probability.PMF.uniformOfFintype P.Seed).bind (fun _ =>
    (tableLaw (P := P)).bind (fun C => next ⟨first,C⟩ (rr (C x)))) =
    (Cslib.Probability.PMF.uniformOfFintype P.Seed).bind (fun ρ =>
    (tableLaw (P := P)).bind (fun C => next ⟨first,Function.update C x ρ⟩ (rr ρ)))
  rw [PMF.bind_const,PMF.bind_comm (Cslib.Probability.PMF.uniformOfFintype P.Seed)]
  exact Receiver.Bind.unif_point_resample x (fun C ρ => next ⟨first,C⟩ (rr ρ))

end QromOT.BatchOT.FS.PassiveExchange
