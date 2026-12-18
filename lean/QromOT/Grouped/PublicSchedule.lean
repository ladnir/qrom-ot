import QromOT.Grouped.SceneLaw
import QromOT.Grouped.Experiments

/-! # The authenticated schedule with both parties honest

The public messages can depend on the first accepted inputs. The
answer to a receiver poll always uses the actual inputs.
-/
noncomputable section
namespace QromOT.BatchOT.Grouped.Shape.Encoding
open Cslib Cslib.Quantum Cslib.Crypto.Protocols.UC Cslib.Crypto.Protocols.UC.Quantum
open Cslib.Crypto.Protocols.UC.Quantum.ProgrammableRO (State)
open QromOT.BatchOTq
set_option synthInstance.maxSize 2400
set_option maxHeartbeats 340000
variable {P : Params} {S : Shape P}

namespace PublicRun
open Finset Cslib.Probability.PMF
open scoped Classical BigOperators
local notation "𝒰" => Cslib.Probability.PMF.uniformOfFintype


structure Book (S : Shape P) where
  key : S.First
  response : S.Response
  third : P.Choice → Correction P
  last : P.Choice → P.Pairs → Payload P

inductive Clock (P : Params)
  | start (m : Option P.Pairs) (b : Option P.Choice)
  | keys (m : Option P.Pairs) (b : Option P.Choice)
  | replied (m : Option P.Pairs) (b : Option P.Choice)
  | corrected (m : Option P.Pairs) (b : P.Choice)
  | sent (m : P.Pairs) (b : P.Choice)
  | done (m : P.Pairs) (b : P.Choice)

def Clock.ideal : Clock P → BatchState P
  | .start m b | .keys m b | .replied m b => ⟨m,b,false,false⟩
  | .corrected m b => ⟨m,some b,false,false⟩
  | .sent m b => ⟨some m,some b,false,false⟩
  | .done m b => ⟨some m,some b,true,false⟩

def accept (v : BatchState P) : Clock P → Clock P
  | .start _ _ => .start v.senderMsgs v.receiverChoice
  | .keys _ _ => .keys v.senderMsgs v.receiverChoice
  | .replied _ _ => .replied v.senderMsgs v.receiverChoice
  | .corrected _ b => .corrected v.senderMsgs b
  | x => x

def advance : Fin 2 → Clock P → Clock P
  | 1,.start m b => .keys m b
  | 0,.keys m b => .replied m b
  | 1,.replied m (some b) => .corrected m b
  | 0,.corrected (some m) b => .sent m b
  | 1,.sent m b => .done m b
  | _,x => x

variable (F : Book S)
def fromS : Clock P → Option S.Message
  | .start .. | .keys .. => none
  | .replied .. | .corrected .. => some (.response F.response)
  | .sent m b | .done m b => some (.payload (F.last b m))

def fromR : Clock P → Option S.Message
  | .start .. => none
  | .keys .. | .replied .. => some (.keys F.key)
  | .corrected _ b | .sent _ b | .done _ b => some (.correction (F.third b))

def emit : Fin 2 → Clock P → Option S.Message
  | 1,.start .. => some (.keys F.key)
  | 0,.keys .. => some (.response F.response)
  | 1,.replied _ (some b) => some (.correction (F.third b))
  | 0,.corrected (some m) b => some (.payload (F.last b m))
  | _,_ => none

def notice (q : S.Schedule) (x : Clock P) : Option S.Message :=
  match q with
  | .read i => if i = 0 then fromS F x else fromR F x
  | .deliver i => emit F i x
  | .inject .. => none

def act : Action S (Clock P)
  | .inl (j,v),x => let y := inputStep j v x.ideal; (y.1,accept y.2 x)
  | .inr (.inl _),x => (.inl none,x)
  | .inr (.inr q),x => (.inr (notice F q x),match q with
    | .deliver i => advance i x
    | _ => x)

theorem input_ideal (j : Fin 2) (u : BatchInput P) (x : Clock P) :
    (accept (inputStep j u x.ideal).2 x).ideal = (inputStep j u x.ideal).2 := by
  rcases x with ⟨_|_,_|_⟩|⟨_|_,_|_⟩|⟨_|_,_|_⟩|⟨_|_,_⟩|⟨_,_⟩|⟨_,_⟩ <;> fin_cases j <;> cases u <;> rfl

end PublicRun
end QromOT.BatchOT.Grouped.Shape.Encoding
