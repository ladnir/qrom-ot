import QromOT.Efficiency.Sampling.HonestForeign

/-! # Native passive tables recovered from the packed header -/
noncomputable section
namespace QromOT.BatchOT.Global.CertifiedFixed
open Cslib Cslib.Quantum Cslib.Crypto.Protocols.UC Cslib.Crypto.Protocols.UC.Quantum
open QromOT.BatchOTq QromOT.BatchOT.FS QromOT.BatchOTq.Receiver.Rows QromOT.BatchOT.FS.Domains
open AuthenticatedLayout AuthReceiverReplay SessionRouting CertifiedHash

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1000000

variable {X : Type} {F : X → Params} {S : X → Type} [∀ p, Session (S p)] [∀ p, DecidableEq (S p)]
  {b : X → ℕ} {code : ∀ p, S p ↪ BitString (b p)} {C : ∀ p, Codecs (F p)} {sid : ∀ p, S p}
  {enc : X ↪ List Bool} (D : DoubleCircuit enc code C sid)

private theorem unpack_point {P : Params} {Sid : Type}
    {a : ForeignSeed.Bank P Sid} {j : Sid} {base : FixedTables.Tables P}
    (h : ∀ x, a (j,x) = readTables (fun _ : Sid => base) (j,x)) :
    unpack a j = base :=
  congrArg (fun f : (x : Key P) → Value x =>
    unpack (fun q : Sid × Key P => f q.2) j) (funext h)

private theorem unpack_congr {P : Params} {Sid : Type}
    {a b : ForeignSeed.Bank P Sid} {j : Sid}
    (h : ∀ x, a (j,x) = b (j,x)) : unpack a j = unpack b j :=
  congrArg (fun f : (x : Key P) → Value x =>
    unpack (fun q : Sid × Key P => f q.2) j) (funext h)

theorem unpack_clean {P : Params} {Sid : Type} [Session Sid] [DecidableEq Sid]
    [Nonempty P.Table] [Nonempty P.Seed] [Nonempty P.OutSeed]
    [Nonempty {Δ : P.L // P.π Δ = 1}] [Nonempty P.Salt] [Nonempty P.Offset] [Nonempty P.OutSalt]
    (H : RowHiding P) (sid : Sid) (encS : ProbComp P.EncCoins) (keyS : ProbComp P.KeyCoins)
    (a : ForeignSeed.Bank P Sid) (base : FixedTables.Tables P) (other : ForeignSeed.Bank P Sid)
    (ch : CorruptSender.Lattice.Challenge P) (κ : ℕ) (D : HonestPlan P Sid) (scratch : ℕ)
    (ht : ∀ x, a (sid,x) = readTables (fun _ : Sid => base) (sid,x))
    (hf : ∀ j, j ≠ sid → ∀ x, a (j,x) = other (j,x)) :
    honestClean H sid encS keyS (unpack a sid) (unpack a) ch κ D scratch =
      honestClean H sid encS keyS base (unpack other) ch κ D scratch := by
  rw [unpack_point ht]
  exact honestClean_foreign H sid encS keyS base (fun j hj => unpack_congr (hf j hj)) ch κ D scratch

end QromOT.BatchOT.Global.CertifiedFixed
