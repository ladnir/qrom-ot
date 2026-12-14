import QromOT.Efficiency.Oracle.Hash.Binary
import QromOT.Efficiency.Oracle.Foreign.Family
import QromOT.Security.FiatShamir.FSSeededTests

namespace QromOT.BatchOT.CertifiedHash
open Cslib Global

/-- Coordinates for a typed hash domain. Addresses only require an injection. -/
structure Coordinates (X Y : Type) where
  addressWidth : ℕ
  replyWidth : ℕ
  address : X ↪ BitString addressWidth
  reply : BitString replyWidth ≃ Y

namespace Coordinates

def fieldWidth {X Y : Type} (c : Coordinates X Y) : ℕ :=
  max 1 (max c.addressWidth c.replyWidth)

noncomputable def hash {X Y : Type} (c : Coordinates X Y) : FS.Seeded.PolyHash X Y :=
  binary (w := c.fieldWidth) (by unfold fieldWidth; omega)
    (by unfold fieldWidth; omega) (by unfold fieldWidth; omega) c.address c.reply

/-- Extend a domain across sessions without enumerating the session type. -/
def withSession {X Y Sid : Type} {s : ℕ} (c : Coordinates X Y)
    (sid : Sid ↪ BitString s) : Coordinates (Sid × X) Y where
  addressWidth := s + c.addressWidth
  replyWidth := c.replyWidth
  address := pairWord sid c.address
  reply := c.reply

end Coordinates

/-- The exact hash choices for all eleven global bank kinds. -/
noncomputable def foreign {P : Params} {Sid : Type} {s : ℕ}
    (sid : Sid ↪ BitString s)
    (c : ∀ i, Coordinates (ForeignSeed.Arg P i) (ForeignSeed.Result P i)) :
    ForeignSeed.Hashes P Sid :=
  fun i => ((c i).withSession sid).hash

/-- The matching exact hash choices for the target-session tests. -/
noncomputable def target {P : Params}
    (c : ∀ i, Coordinates (ForeignSeed.Arg P i) (ForeignSeed.Result P i)) :
    FS.Seeded.Hashes P where
  main := fun d => (c (.inl d)).hash
  F := BinaryField (c (.inr none)).fieldWidth
  G := BitString (c (.inr none)).replyWidth
  enc := (c (.inr none)).hash.enc ()
  out := (c (.inr none)).hash.out ()
  onto := (c (.inr none)).hash.onto ()
  digest := (c (.inr none)).reply
  first := (c (.inr (some false))).hash
  challenge := (c (.inr (some true))).hash

end QromOT.BatchOT.CertifiedHash
