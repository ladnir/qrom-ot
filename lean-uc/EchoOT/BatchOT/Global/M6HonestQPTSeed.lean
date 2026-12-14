import EchoOT.BatchOT.Global.M6HonestQPTDispatch

/-! Explicit defaults for malformed challenge replies. -/
noncomputable section
namespace EchoOT.BatchOT.Global.M6HonestQPTSeed

open Cslib Cslib.Quantum Cslib.Crypto.Protocols.UC EchoOT.BatchOT EchoOT.BatchOTq Compact
open Programmable SessionRouting ReceiverPhysicalTrigger ReceiverHonestProgram
open M6HonestQPTDispatch

variable {P : Params} {Sid : Type} [DecidableEq Sid]

def response (seed : P.Seed) (dflt : P.Table) (c : SendCoins P)
    (K : P.Flight1) : Code P (P.Flight4 × P.L) := do
  let p ← readValue dflt (packetReads K) (packetReads₂ K) (fun T => Sender.packet T c K)
  let dg ← binding p
  let d ← first K
  let y ← get .challenge (code (FS.Digests P) (d,dg))
  let ρ := (decode P.Seed y).getD seed
  let td ← readValue dflt (tagReads ρ) (tagReads₂ c ρ)
    (fun T => (Sender.tags T c ρ, Sender.delta T c ρ))
  return ((p, td.1), td.2)

theorem response_eval (sid : Sid) (g : State P Sid)
    (seed : P.Seed) (dflt : P.Table) (c : SendCoins P) (K : P.Flight1) :
    ProbOracleComp.runWith (algebraic sid) (response seed dflt c K) g =
      PMF.pure (FS.respond (g.tables sid).main ⟨(g.tables sid).first,(g.tables sid).challenge⟩
        (g.tables sid).bind c K,g) := by
  have pk := readValue_eval sid g dflt (packetReads K) (packetReads₂ K) (fun T => Sender.packet T c K)
    (fun _ h₁ => packetReads₂_congr K h₁) (fun _ h₁ h₂ => packet_congr c K h₁ h₂)
  have tag (ρ : P.Seed) := readValue_eval sid g dflt (tagReads ρ) (tagReads₂ c ρ)
    (fun T => (Sender.tags T c ρ,Sender.delta T c ρ)) (fun _ h₁ => tagReads₂_congr c ρ h₁)
    (fun _ h₁ h₂ => tags_congr c ρ h₁ h₂)
  simp only [response,binding,first,ReceiverHonestProgram.get,ProbOracleComp.runWith_bind,ProbOracleComp.runWith_query,
    ProbOracleComp.runWith_pure,pk,tag,algebraic,PMF.pure_bind,
    ReceiverBasisRead.portAnswer_first_decode,ReceiverBasisRead.portAnswer_challenge_decode,
    ReceiverBasisRead.portAnswer_bind_decode,Option.getD_some,FS.respond,FS.seed]

def check (seed : P.Seed) (dflt : P.Table) (r : RecvCoins P) (d : BitVec P.wb) (reply : P.Flight4) :
    Code P (Option (P.Row → P.L)) := do
  let h ← binding reply.1
  let y ← get .challenge (code (FS.Digests P) (d,h))
  let ρ := (decode P.Seed y).getD seed
  let c := {r with ρ}
  readValue dflt (flight4Reads c) (flight4Reads₂ c reply)
    (fun T => Receiver.onFlight4 T (fun _ => h) c (some h) (some reply))

theorem check_eval (sid : Sid) (g : State P Sid) (dflt : P.Table)
    (r : RecvCoins P) (d : BitVec P.wb) (reply : P.Flight4) :
    let t := g.tables sid
    ProbOracleComp.runWith (algebraic sid) (check seed dflt r d reply) g =
      PMF.pure (FS.check t.main ⟨t.first,t.challenge⟩ t.bind r d reply,g) := by
  let t := g.tables sid
  let h := t.bind reply.1
  let c := {r with ρ := t.challenge (d,h)}
  have eq := readValue_eval sid g dflt (flight4Reads c) (flight4Reads₂ c reply)
    (fun T => Receiver.onFlight4 T (fun _ => h) c (some h) (some reply))
    (fun _ h₁ => flight4Reads₂_congr c reply h₁)
    (fun _ h₁ h₂ => onFlight4_congr c (fun _ => h) h reply h₁ h₂)
  simp only [check,binding,ReceiverHonestProgram.get,ProbOracleComp.runWith_bind,
    ProbOracleComp.runWith_query,ProbOracleComp.runWith_pure,algebraic,PMF.pure_bind,
    ReceiverBasisRead.portAnswer_bind_decode,ReceiverBasisRead.portAnswer_challenge_decode, Option.getD_some]
  rw [eq]
  simp only [FS.check,Receiver.onFlight4,Receiver.accepts,decide_true,Bool.true_and,Bool.and_eq_true,
    decide_eq_true_eq]
  rfl

def sender (seed : P.Seed) (d : P.Table) :=
  sendWith (response seed d) (ReceiverRealReads.payload d)

def receiver (seed : P.Seed) (d : P.Table) :=
  recvWith (OTReal.firstFlight d) (check seed d) (OTReal.decodePayload d)

def schedule (seed : P.Seed) (d : P.Table) := senderWith (sender seed d)

def network (C : Finset (Fin 2)) (seed : P.Seed) (d : P.Table) :=
  localWith (sender seed d) (receiver seed d) C

theorem sender_eval [Nonempty P.Seed] (sid : Sid) (g : State P Sid) (seed : P.Seed)
    (d : P.Table) (s : ReceiverRealReads.Memory P) :
    ProbOracleComp.runWith (algebraic sid) (sender seed d s) g =
      ProbOracleComp.runWith (algebraic sid) (ReceiverRealReads.senderStep d s) g := by
  rw [← sendWith_native d s]
  unfold sender sendWith
  cases sendFlight s <;> simp only [ProbOracleComp.runWith_bind, response_eval,
    ReceiverRealReads.response_eval]

theorem receiver_eval [Nonempty P.Seed] (sid : Sid) (g : State P Sid) (seed : P.Seed)
    (d : P.Table) (start : Bool) (s : OTReal.Local P) :
    ProbOracleComp.runWith (algebraic sid) (receiver seed d start s) g =
      ProbOracleComp.runWith (algebraic sid) (OTReal.recv d start s) g := by
  rw [← recvWith_native d start s]
  unfold receiver recvWith
  cases recvFlight start s <;> simp only [ProbOracleComp.runWith_bind, check_eval, OTReal.checked_eval]

theorem schedule_eval [Nonempty P.Seed] (sid : Sid) (g : State P Sid) (seed : P.Seed)
    (d : P.Table) (q : ReceiverRuntime.Schedule P) (s : ReceiverRealReads.Memory P) :
    ProbOracleComp.runWith (algebraic sid) (schedule seed d q s) g =
      ProbOracleComp.runWith (algebraic sid) (ReceiverReal.schedule d q s) g := by
  rw [← senderWith_native d q s]
  unfold schedule senderWith
  cases senderPlan q s <;> simp only [sender_eval]

theorem network_eval [Nonempty P.Seed] (sid : Sid) (g : State P Sid) (seed : P.Seed) (d : P.Table)
    (C : Finset (Fin 2)) (q : ReceiverRuntime.Schedule P) (s : OTReal.Local P) :
    ProbOracleComp.runWith (algebraic sid) (network C seed d q s) g =
      ProbOracleComp.runWith (algebraic sid) (OTReal.network C d q s) g := by
  rw [← localWith_native d C q s]
  unfold network localWith
  cases localPlan C q s <;> simp only [ProbOracleComp.runWith_bind, sender_eval, receiver_eval]

end EchoOT.BatchOT.Global.M6HonestQPTSeed
