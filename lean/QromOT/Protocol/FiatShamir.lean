module

public import QromOT.Protocol.Interactive.Machine

/-! # Fiat–Shamir response and verification for arbitrary batch parameters -/

@[expose] public noncomputable section
namespace QromOT.BatchOT.FS

variable {P : Params}

/-- The two additional domain-separated tables, for a fixed session. -/
structure Hashes (P : Params) where
  first : P.Flight1 → BitVec P.wb
  challenge : BitVec P.wb × BitVec P.wb → P.Seed

def seed (H : Hashes P) (bind : P.BindTable) (K : P.Flight1) (L : P.Packet) :=
  H.challenge (H.first K, bind L)

/-- Sender round two: the wire response and the private difference needed in round four. -/
def respond (T : P.Table) (H : Hashes P) (bind : P.BindTable) (s : SendCoins P)
    (K : P.Flight1) : P.Flight4 × P.L :=
  let L := Sender.packet T s K
  let ρ := seed H bind K L
  ((L, Sender.tags T s ρ), Sender.delta T s ρ)

/-- Receiver checks the actual response, including every public row format, before correcting. -/
def check (T : P.Table) (H : Hashes P) (bind : P.BindTable) (r : RecvCoins P)
    (firstDigest : BitVec P.wb) (reply : P.Flight4) : Option (P.Row → P.L) :=
  let ρ := H.challenge (firstDigest, bind reply.1)
  if (∀ i, P.formatValid (reply.1.2.2.2 i) = true) ∧ Receiver.checksPass T r ρ reply then
    some (Receiver.labels T r ρ reply.1)
  else none

theorem check_eq_interactive (T : P.Table) (H : Hashes P) (bind : P.BindTable)
    (r : RecvCoins P) (K : P.Flight1) (reply : P.Flight4) :
    check T H bind r (H.first K) reply = Receiver.onFlight4 T bind
      { r with ρ := seed H bind K reply.1 } (some (bind reply.1)) (some reply) := by
  let ρ := seed H bind K reply.1
  change (if _ ∧ Receiver.checksPass T r ρ reply = true then some _ else none) = _
  simp only [Receiver.onFlight4, Receiver.accepts, decide_true, Bool.true_and, Bool.and_eq_true,
    decide_eq_true_eq]
  rfl

end QromOT.BatchOT.FS
