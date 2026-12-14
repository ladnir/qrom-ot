import QromOT.Efficiency.Sampling.Parser

/-! # A sender test driven by raw descriptors and a single key vector -/
noncomputable section
namespace QromOT.BatchOT.Global.CertifiedFixed
open Cslib Cslib.Quantum Cslib.Crypto Cslib.Crypto.Protocols.UC Cslib.Crypto.Protocols.UC.Quantum
open QromOT.BatchOTq CorruptSender QromOT.BatchOT.FS QromOT.BatchOT.FS.KeyMemory
open QromOT.BatchOT.FS.Seeded QromOT.BatchOT.FS.Domains
open AuthenticatedLayout AuthReceiverReplay CertifiedHash AuthenticatedAbsorb
open AuthReceiverReplayCaller (LocalL LocalR LegacyL LegacyR ScopedCaller environment)

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 430000

variable {X : Type} {F : X → Params} {S : X → Type}
  [∀ p, Session (S p)] [∀ p, DecidableEq (S p)]
  {enc : X ↪ List Bool} {s : X → ℕ} {code : ∀ p, S p ↪ BitString (s p)}
  {C : ∀ p, Codecs (F p)} {sid : ∀ p, S p}
  {AQ AR : Type} {LA : ℕ → AQ → Type}

variable (D : DoubleCircuit enc code C sid)

abbrev Header (P : Params) := List QueryData × Lattice.Challenge P

def deckTables (p : X) (h : Header (F p)) (d : Coins (F p)) : S p → FixedTables.Tables (F p) :=
  let ts := unpack (CertifiedHash.lookup code C sid p h.1)
  let t := ts (sid p)
  Function.update ts (sid p) { t with main := d.table h.2 t.main }

private theorem unpack_eq {P : Params} {Sid : Type}
    {a b : ForeignSeed.Bank P Sid} {j : Sid} (h : ∀ x, a (j,x) = b (j,x)) :
    unpack a j = unpack b j :=
  congrArg (fun f : (x : Key P) → Value x =>
    unpack (fun q : Sid × Key P => f q.2) j) (funext h)

theorem deckTables_seed (p : X) {k : Bool → ℕ} (seeds : DomainSeed (code p) (C p) k)
    (ch : Lattice.Challenge (F p)) :
    deckTables (code := code) (C := C) (sid := sid) p (nativeBank (code p) (C p) seeds,ch) =
      directTables (code p) (C p) (sid p) seeds ch := by
  funext d j
  simp only [deckTables,lookup_seed_target,directTables]
  by_cases h : j = sid p
  · subst j
    simp only [Function.update_self]
  rw [Function.update_of_ne h,Function.update_of_ne h,lookup_seed]
  have hl (x : Key (F p)) := splitSeedTable_foreign (code p) (C p) (sid p) seeds (j,x) h
  exact unpack_eq (a := splitSeedTable (code p) (C p) (sid p) seeds)
    (b := ForeignSeed.table (CertifiedHash.foreign (code p) (C p)) (foreignSeedOf (code p) (C p) seeds))
    (j := j) hl

end QromOT.BatchOT.Global.CertifiedFixed
