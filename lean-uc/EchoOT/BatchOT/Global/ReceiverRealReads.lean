import EchoOT.BatchOT.Global.ReceiverHonestProgram

/-! The real sender's finite read programs for its response and payload. -/
noncomputable section
namespace EchoOT.BatchOT.Global.ReceiverRealReads

open Cslib Cslib.Quantum Cslib.Crypto.Protocols.UC EchoOT.BatchOT EchoOT.BatchOTq Compact
open Programmable SessionRouting ReceiverPhysicalTrigger ReceiverHonestProgram

variable {P : Params} {Sid : Type} [DecidableEq Sid]

def response [Nonempty P.Seed] (dflt : P.Table) (c : SendCoins P)
    (K : P.Flight1) : Code P (P.Flight4 × P.L) := do
  let p ← readValue dflt (packetReads K) (packetReads₂ K) (fun T => Sender.packet T c K)
  let dg ← binding p
  let d ← first K
  let y ← get .challenge (code (FS.Digests P) (d,dg))
  let ρ := (decode P.Seed y).getD (Classical.choice ‹Nonempty P.Seed›)
  let td ← readValue dflt (tagReads ρ) (tagReads₂ c ρ)
    (fun T => (Sender.tags T c ρ, Sender.delta T c ρ))
  return ((p, td.1), td.2)

theorem response_eval [Nonempty P.Seed] (sid : Sid) (g : State P Sid)
    (dflt : P.Table) (c : SendCoins P) (K : P.Flight1) :
    ProbOracleComp.runWith (algebraic sid) (response dflt c K) g =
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

def payload (dflt : P.Table) (c : SendCoins P) (msgs : P.Pairs)
    (reply : P.Flight4 × P.L) (f5 : P.Flight5) : Code P (Option P.Flight6) :=
  readValue dflt (flight6Reads c reply f5) (fun _ => ∅)
    (fun T => Sender.flight6 T c msgs (some reply) (some f5))

theorem payload_eval (sid : Sid) (g : State P Sid) (dflt : P.Table)
    (c : SendCoins P) (msgs : P.Pairs) (reply : P.Flight4 × P.L) (f5 : P.Flight5) :
    ProbOracleComp.runWith (algebraic sid) (payload dflt c msgs reply f5) g =
      PMF.pure (Sender.flight6 (g.tables sid).main c msgs (some reply) (some f5),g) :=
  readValue_eval sid g dflt (flight6Reads c reply f5) (fun _ => ∅)
    (fun T => Sender.flight6 T c msgs (some reply) (some f5)) (fun _ _ => rfl)
    (fun _ h _ => flight6_congr c msgs reply f5 h)

structure Memory (P : Params) where
  coins : SendCoins P
  pairs : Option P.Pairs := none
  sender : Option (P.Flight4 × P.L) := none
  sentPayload : Bool := false
  fromSender : Option (FS.Message P) := none
  fromReceiver : Option (FS.Message P) := none

def Memory.ofFS (st : FS.State P) : Memory P :=
  ⟨st.s, st.pairs, st.sender, st.sentPayload, st.fromSender, st.fromReceiver⟩

def party (i : Fin 2) (x : BatchInput P) (st : Memory P) :
    Option (OTOutput P.Output) × Memory P :=
  match x with
  | .send m =>
    if i = 0 ∧ st.pairs.isNone then (none, {st with pairs := some m}) else (none,st)
  | _ => (none,st)

omit [DecidableEq Sid] in
theorem party_eq (i : Fin 2) (x : BatchInput P) (st : FS.State P) :
    party i x (Memory.ofFS st) =
      ((FS.party {1} i x st).1, Memory.ofFS (FS.party {1} i x st).2) := by
  fin_cases i <;> cases x <;> simp [party, FS.party, Memory.ofFS] ; split <;> rfl

def senderStep [Nonempty P.Seed] (dflt : P.Table) (st : Memory P) :
    Code P (Option (FS.Message P) × Memory P) :=
  match st.fromReceiver, st.sender, st.sentPayload with
  | some (.keys K), none, false => do
    let reply ← response dflt st.coins K
    let out := some (.response reply.1)
    return (out, {st with sender := some reply, fromSender := out})
  | some (.correction u), some reply, false =>
    match st.pairs with
    | some msgs => do
      let out := (← payload dflt st.coins msgs reply u).map FS.Message.payload
      return (out, {st with sentPayload := true, fromSender := out})
    | none => pure (none, st)
  | _, _, _ => pure (none, st)

theorem senderStep_eval [Nonempty P.Seed] (sid : Sid) (g : State P Sid) (dflt : P.Table)
    (st : FS.State P) (hm : st.T = (g.tables sid).main) (hb : st.bind = (g.tables sid).bind)
    (hh : st.H = ⟨(g.tables sid).first,(g.tables sid).challenge⟩) :
    ProbOracleComp.runWith (algebraic sid) (senderStep dflt (Memory.ofFS st)) g =
      PMF.pure (((FS.senderStep st).1, Memory.ofFS (FS.senderStep st).2),g) := by
  rcases st with ⟨T,b,H,r,c,ch,p,phase,reply,sent,out,inbox⟩
  dsimp only at hm hb hh
  subst T
  subst b
  subst H
  cases inbox <;> (try cases ‹FS.Message P›) <;> cases reply <;> cases sent <;> cases p <;>
    simp [senderStep, FS.senderStep, Memory.ofFS,
      ProbOracleComp.runWith_pure, response_eval, payload_eval]

end EchoOT.BatchOT.Global.ReceiverRealReads
