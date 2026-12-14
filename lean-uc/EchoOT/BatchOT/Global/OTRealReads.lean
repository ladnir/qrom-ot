import EchoOT.BatchOT.Global.ReceiverReal

/-! # The real receiver's finite reads from the public four-domain oracle -/
noncomputable section
namespace EchoOT.BatchOT.Global.OTReal

open Cslib Cslib.Quantum Cslib.Crypto.Protocols.UC EchoOT.BatchOT EchoOT.BatchOTq Compact
open Programmable SessionRouting ReceiverPhysicalTrigger ReceiverHonestProgram

variable {P : Params} {Sid : Type} [DecidableEq Sid]

def firstFlight (dflt : P.Table) (r : RecvCoins P) : Code P (P.Flight1 × BitVec P.wb) := do
  let K ← readValue dflt (flight1Reads r) (flight1Reads₂ r) (fun T => Receiver.flight1 T r)
  let d ← first K
  return (K,d)

theorem firstFlight_eval (sid : Sid) (g : State P Sid) (dflt : P.Table) (r : RecvCoins P) :
    let t := g.tables sid
    let K := Receiver.flight1 t.main r
    ProbOracleComp.runWith (algebraic sid) (firstFlight dflt r) g = PMF.pure ((K,t.first K),g) := by
  let keys := readValue_eval sid g dflt (flight1Reads r) (flight1Reads₂ r) (fun T => Receiver.flight1 T r)
    (fun _ h => flight1Reads₂_congr r h) (fun _ h₁ h₂ => flight1_congr r h₁ h₂)
  simp only [firstFlight,first,ReceiverHonestProgram.get,ProbOracleComp.runWith_bind,
    ProbOracleComp.runWith_query,ProbOracleComp.runWith_pure,keys,algebraic,PMF.pure_bind,
    ReceiverBasisRead.portAnswer_first_decode]

def checked [Nonempty P.Seed] (dflt : P.Table) (r : RecvCoins P) (d : BitVec P.wb) (reply : P.Flight4) :
    Code P (Option (P.Row → P.L)) := do
  let h ← binding reply.1
  let y ← get .challenge (code (FS.Digests P) (d,h))
  let ρ := (decode P.Seed y).getD (Classical.choice ‹Nonempty P.Seed›)
  let c := {r with ρ}
  readValue dflt (flight4Reads c) (flight4Reads₂ c reply)
    (fun T => Receiver.onFlight4 T (fun _ => h) c (some h) (some reply))

theorem checked_eval [Nonempty P.Seed] (sid : Sid) (g : State P Sid) (dflt : P.Table)
    (r : RecvCoins P) (d : BitVec P.wb) (reply : P.Flight4) :
    let t := g.tables sid
    ProbOracleComp.runWith (algebraic sid) (checked dflt r d reply) g =
      PMF.pure (FS.check t.main ⟨t.first,t.challenge⟩ t.bind r d reply,g) := by
  let t := g.tables sid
  let h := t.bind reply.1
  let c := {r with ρ := t.challenge (d,h)}
  have eq := readValue_eval sid g dflt (flight4Reads c) (flight4Reads₂ c reply)
    (fun T => Receiver.onFlight4 T (fun _ => h) c (some h) (some reply))
    (fun _ h₁ => flight4Reads₂_congr c reply h₁)
    (fun _ h₁ h₂ => onFlight4_congr c (fun _ => h) h reply h₁ h₂)
  simp only [checked,binding,ReceiverHonestProgram.get,ProbOracleComp.runWith_bind,
    ProbOracleComp.runWith_query,ProbOracleComp.runWith_pure,algebraic,PMF.pure_bind,
    ReceiverBasisRead.portAnswer_bind_decode,ReceiverBasisRead.portAnswer_challenge_decode, Option.getD_some]
  rw [eq]
  simp only [FS.check,Receiver.onFlight4,Receiver.accepts,decide_true,Bool.true_and,Bool.and_eq_true,
    decide_eq_true_eq]
  rfl

def decodePayload (dflt : P.Table) (r : RecvCoins P) (σ : P.Choice)
    (labels : P.Row → P.L) (m : P.Flight6) : Code P (Option P.Output) :=
  readValue dflt (outputReads r σ labels m) (fun _ => ∅)
    (fun T => Receiver.output T r σ (some labels) (some m))

theorem decodePayload_eval (sid : Sid) (g : State P Sid) (dflt : P.Table)
    (r : RecvCoins P) (σ : P.Choice) (labels : P.Row → P.L) (m : P.Flight6) :
    ProbOracleComp.runWith (algebraic sid) (decodePayload dflt r σ labels m) g =
      PMF.pure (Receiver.output (g.tables sid).main r σ (some labels) (some m),g) :=
  readValue_eval sid g dflt (outputReads r σ labels m) (fun _ => ∅)
    (fun T => Receiver.output T r σ (some labels) (some m))
    (fun _ _ => rfl) (fun _ h₁ _ => output_congr r σ labels m h₁)

end EchoOT.BatchOT.Global.OTReal
