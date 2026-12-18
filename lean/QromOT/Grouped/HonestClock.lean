import QromOT.Grouped.PublicSchedule
import QromOT.Grouped.Translate

/-! # Mapping the public schedule to the honest parties, up to decryption error -/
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

variable (T : S.Table) (r : S.Receiver) (s : S.Sender)

def script (k : S.First) (b : S.G → S.A) (v : P.OutSeed)
    (R : S.Response) (δ : P.L) : Book S :=
  let x := eff s.base (fun _ => δ) (bit b)
  let u := fun σ : P.Choice => (v,fun j => σ j + P.π (mix (P.outRow v j) x))
  ⟨k,R,u,fun σ M => send T s M δ (u σ)⟩

def story (k : S.First) (b : S.G → S.A) (v : P.OutSeed) :=
  let a := respond T s k
  script T s k b v a.1 a.2

def realBook := story T s (first T r) r.choice r.matrix

def hidden (F : Book S) : Book S := ⟨F.key,F.response,fun _ => F.third 0,fun _ _ => F.last 0 0⟩

def vals := eff s.base (fun _ => (respond T s (first T r)).2) (raw r)

def memory (x : Clock P) : S.Memory :=
  let F := realBook T r s
  let d := (respond T s (first T r)).2
  { r,s,choice := x.ideal.receiverChoice,pairs := x.ideal.senderMsgs
    fromSender := fromS F x, fromReceiver := fromR F x
    phase := match x with
      | .start .. => .start
      | .keys .. | .replied .. => .checking (T ⟨.first,F.key⟩)
      | .corrected .. | .sent .. => .waiting (vals T r s)
      | .done m b => .done (.delivered (select m b))
    delta := match x with
      | .start .. | .keys .. => none
      | _ => some d
    sent := match x with
      | .sent .. | .done .. => true
      | _ => false }

theorem party_step (j : Fin 2) (u : BatchInput P) (x : Clock P) :
    party ∅ j u (memory T r s x) =
      ((inputStep j u x.ideal).1,memory T r s (accept (inputStep j u x.ideal).2 x)) := by
  rcases x with ⟨_|_,_|_⟩|⟨_|_,_|_⟩|⟨_|_,_|_⟩|⟨_|_,_⟩|⟨_,_⟩|⟨_,_⟩ <;> fin_cases j <;> cases u <;> rfl

def Correct : Prop := Decodes T r s s.difference.val ∧ valid (body T s (first T r) s.difference.val)

theorem recv_eq (hc : Correct T r s) (m : P.Pairs) (b : P.Choice) :
    receive T r b (vals T r s) ((realBook T r s).last b m) = select m b := by
  have he := run_correct T r s hc.1 hc.2 b m
  unfold run at he
  dsimp only at he
  rw [verified T r s hc.1 hc.2,Option.map_some] at he
  exact Option.some.inj he

theorem check_move (hc : Correct T r s) (m : Option P.Pairs) (b : P.Choice) :
    receiverAt T true (memory T r s (.replied m (some b))) =
      (some (.correction ((realBook T r s).third b)),memory T r s (.corrected m b)) := by
  have h : verify T r (T ⟨.first,(realBook T r s).key⟩) (realBook T r s).response =
      some (vals T r s) := verified T r s hc.1 hc.2
  dsimp only [receiverAt,memory,fromS,Clock.ideal]
  rw [h]
  rfl

theorem finish_move (hc : Correct T r s) (m : P.Pairs) (b : P.Choice) :
    receiverAt T true (memory T r s (.sent m b)) =
      (none,memory T r s (.done m b)) := by
  dsimp only [receiverAt,memory,fromS,Clock.ideal]
  rw [recv_eq T r s hc]
  rfl

def next (q : S.Schedule) (x : Clock P) := match q with
  | .deliver i => advance i x
  | _ => x

theorem network_step (hc : Correct T r s) (q : S.Schedule) (x : Clock P) :
    networkAt T ∅ q (memory T r s x) =
      (notice (realBook T r s) q x,memory T r s (next q x)) := by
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

end PublicRun
end QromOT.BatchOT.Grouped.Shape.Encoding
