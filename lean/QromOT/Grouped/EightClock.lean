module
public import QromOT.Grouped.EightNative
import Mathlib.Tactic.FinCases

/-! # Delivery of the selected vector under an arbitrary honest schedule

A clock separates input readiness, release and the four public messages.
On decoding success the clock refines every real transition. -/

@[expose] public noncomputable section
namespace QromOT.BatchOT.Grouped.Eight
open Cslib Protocol QromOT.BatchOT.Grouped.Eight.Ring
set_option synthInstance.maxSize 3000
set_option maxHeartbeats 900000

namespace Suite
variable {S : Suite}

namespace Encoding.Honest
open Cslib.Crypto.Protocols.UC

structure Script (S : Suite) where
  key : S.KeysMsg
  response : S.ReplyMsg
  third : Bits S.n → Correction S.n
  last : Bits S.n → S.InputPairs → Payload S.n

inductive Clock (S : Suite)
  | start (m : Option S.InputPairs) (b : Option (Bits S.n))
  | keys (m : Option S.InputPairs) (b : Option (Bits S.n))
  | replied (m : Option S.InputPairs) (b : Option (Bits S.n))
  | corrected (m : Option S.InputPairs) (b : Bits S.n)
  | sent (m : S.InputPairs) (b : Bits S.n)
  | done (m : S.InputPairs) (b : Bits S.n)

def Clock.ideal : Clock S → IdealState S
  | .start m b | .keys m b | .replied m b => ⟨m,b,false,false⟩
  | .corrected m b => ⟨m,some b,false,false⟩
  | .sent m b => ⟨some m,some b,false,false⟩
  | .done m b => ⟨some m,some b,true,false⟩

def accept (v : IdealState S) : Clock S → Clock S
  | .start _ _ => .start v.pairs v.choice
  | .keys _ _ => .keys v.pairs v.choice
  | .replied _ _ => .replied v.pairs v.choice
  | .corrected _ b => .corrected v.pairs b
  | x => x

def advance : Fin 2 → Clock S → Clock S
  | 1,.start m b => .keys m b
  | 0,.keys m b => .replied m b
  | 1,.replied m (some b) => .corrected m b
  | 0,.corrected (some m) b => .sent m b
  | 1,.sent m b => .done m b
  | _,x => x

variable (F : Script S)
def fromS : Clock S → Option S.Message
  | .start .. | .keys .. => none
  | .replied .. | .corrected .. => some (.response F.response)
  | .sent m b | .done m b => some (.payload (F.last b m))

def fromR : Clock S → Option S.Message
  | .start .. => none
  | .keys .. | .replied .. => some (.keys F.key)
  | .corrected _ b | .sent _ b | .done _ b => some (.correction (F.third b))

def emit : Fin 2 → Clock S → Option S.Message
  | 1,.start .. => some (.keys F.key)
  | 0,.keys .. => some (.response F.response)
  | 1,.replied _ (some b) => some (.correction (F.third b))
  | 0,.corrected (some m) b => some (.payload (F.last b m))
  | _,_ => none

def notice (q : S.Schedule) (x : Clock S) : Option S.Message :=
  match q with
  | .read i => if i = 0 then fromS F x else fromR F x
  | .deliver i => emit F i x
  | .inject .. => none

def next (q : S.Schedule) (x : Clock S) := match q with
  | .deliver i => advance i x
  | _ => x

theorem input_ideal (j : Fin 2) (u : S.Request) (x : Clock S) :
    (accept (inputStep j u x.ideal).2 x).ideal = (inputStep j u x.ideal).2 := by
  rcases x with ⟨_|_,_|_⟩|⟨_|_,_|_⟩|⟨_|_,_|_⟩|⟨_|_,_⟩|⟨_,_⟩|⟨_,_⟩ <;> fin_cases j <;> cases u <;> rfl

variable (T : S.Book) (r : S.TapeR) (s : S.TapeS)

def packet := first (table T) S.pub r

def resp := replyAt T s (packet T r)

def vals := eff (resp T r s).2.1 (fun _ => (resp T r s).2.2) (raw r)

def script : Script S :=
  let R := resp T r s
  let u := fun σ => correct r S.π S.B σ (vals T r s)
  ⟨packet T r,R.1,u,fun σ M => payloadAt T s R.2 M (u σ)⟩

def memory (x : Clock S) : S.Memory :=
  let F := script T r s
  { r,s,choice := x.ideal.choice,pairs := x.ideal.pairs
    fromSender := fromS F x, fromReceiver := fromR F x
    rp := match x with
      | .start .. => .start
      | .keys .. | .replied .. => .checking F.key
      | .corrected .. | .sent .. => .waiting (vals T r s)
      | .done m b => .done (.delivered (fun j => m j (b j)))
    sp := match x with
      | .start .. | .keys .. => .start
      | .replied .. | .corrected .. => .ready (resp T r s).2
      | _ => .done }

theorem party_step (j : Fin 2) (u : S.Request) (x : Clock S) :
    party ∅ j u (memory T r s x) =
      ((inputStep j u x.ideal).1,memory T r s (accept (inputStep j u x.ideal).2 x)) := by
  rcases x with ⟨_|_,_|_⟩|⟨_|_,_|_⟩|⟨_|_,_|_⟩|⟨_|_,_⟩|⟨_,_⟩|⟨_,_⟩ <;> fin_cases j <;> cases u <;> rfl

def Good : Prop :=
  Decodes (table T) S.decode S.parity r s (packet T r) ∧ S.π s.difference = 1

theorem recv_eq (hc : Good T r s) (m : S.InputPairs) (b : Bits S.n) :
    receive (table T) r S.π S.B b (vals T r s) ((script T r s).last b m) =
      fun j => m j (b j) := by
  have he := run_correct (table T) S.pub S.decode S.parity r s S.π S.B hc.1 hc.2 (even T) b m
  dsimp only [run] at he
  erw [verifies (table T) S.decode S.parity r s S.π hc.1 hc.2 (even T),Option.map_some] at he
  exact Option.some.inj he

theorem check_move (hc : Good T r s) (m : Option S.InputPairs) (b : Bits S.n) :
    (receiverStep true (memory T r s (.replied m (some b)))).step T =
      (some (.correction ((script T r s).third b)),memory T r s (.corrected m b)) := by
  have h : verify (table T) S.decode r S.π (script T r s).key (script T r s).response =
      some (vals T r s) := verifies (table T) S.decode S.parity r s S.π hc.1 hc.2 (even T)
  dsimp only [receiverStep,memory,fromS,Clock.ideal,plan]
  rw [h]
  rfl

theorem finish_move (hc : Good T r s) (m : S.InputPairs) (b : Bits S.n) :
    (receiverStep true (memory T r s (.sent m b))).step T =
      (none,memory T r s (.done m b)) := by
  dsimp only [receiverStep,memory,fromS,Clock.ideal,plan]
  rw [recv_eq T r s hc]
  rfl

theorem network_step (hc : Good T r s) (q : S.Schedule) (x : Clock S) :
    (network ∅ q (memory T r s x)).step T =
      (notice (script T r s) q x,memory T r s (next q x)) := by
  cases q with
  | read => rfl
  | inject => rfl
  | deliver j =>
    fin_cases j
    · cases x with
      | corrected m b => cases m <;> rfl
      | _ => rfl
    · cases x with
      | replied m b => cases b <;> first | rfl | exact check_move T r s hc _ _
      | sent m b => exact finish_move T r s hc m b
      | _ => rfl

end Encoding.Honest

end Suite
end QromOT.BatchOT.Grouped.Eight
