import QromOT.Grouped.Certified.Controller.TypedAux.Call
import QromOT.Efficiency.Simulator.StatusWords

/-! # X3t: the controller's ideal-functionality calls as word queries

An ideal call `Sim.ask n` of a simulator code (`n : Sim.Net`, a routed party request, a backdoor
request or a programming batch) is lowered by the controller certificate to **one word query** on
the routed ideal channel `.inr (.inl ())` of `SimOp Sid`: the request word
`routedIdeal.request k n`, no lent positions (the ideal network lends nothing), the reply cut at
`p.replyBound` and decoded by `routedIdeal.decodeReply k n` (`simIdeal_word`). This is the
four-way analogue of the binary `SimQPTExplicit.networkWord` (`receiver_readiness_word`,
`receiver_install_word`).

* `idealWord req limit post`: the word query with request `req`, reply cut at `limit`,
  post-processed by `post`; `idealWord_ppt` (as `networkWord_ppt`);
* `simIdeal_word`: every lowered ideal call is an `idealWord`;
* the five calls of `Grouped/Action.lean` under `simInterp` (any fetcher):
  `simInterp_status` (post `statusWord`, polynomial time `statusWord_ppt`), `simInterp_signal`,
  `simInterp_submit`, `simInterp_send`, `simInterp_selected` (post `selectedPost`);
* `backdoorRequest_eq`: the request word of a backdoor call does not depend on `k`.
-/
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1600000
set_option synthInstance.maxSize 4096
namespace QromOT.BatchOT.Grouped.Lattice.FourWay
open Cslib Cslib.Quantum Cslib.Crypto Cslib.Probability Cslib.Crypto.Protocols.UC
open Cslib.Crypto.Protocols.UC.Quantum Cslib.Crypto.Protocols.UC.Quantum.Computational
open QromOT.BatchOTq QromOT.BatchOT.Grouped.Shape QromOT.BatchOT.Grouped.Shape.Encoding
open FS.Growing FS.Growing.Regev Certified
open Turing.MultiTapeTM DepWordInterface ComputableInPolyTime
open QromOT.BatchOT.Global.CertifiedNetworkPorts (word readWord)
open QromOT.BatchOT.Global.CertifiedNetworkIdeal (backdoor backdoorReply)
open QromOT.BatchOT.Global.SimQPT (readiness decoded_readiness_ppt)

variable {Sid : Type} [Global.Session Sid] [DecidableEq Sid] (sid : Sid)

/-! ## The word query -/

/-- The routed ideal channel of the controller's imports. -/
abbrev idealChannel : SimOp Sid := .inr (.inl ())

/-- The query word of an ideal call: the request and no lent positions. -/
def idealQueryWord (req : List Bool) : List Bool :=
  encProd encBits (encList encUnary) (req, [])

theorem idealQueryWord_ppt : ComputableInPolyTime idealQueryWord encBits encBits :=
  (ComputableInPolyTime.of_eq (encIn := encProd encBits (encList encUnary)) (encOut := encBits)
    (f := fun x => encProd encBits (encList encUnary) x) fun _ => rfl).comp
      ((id' (encIn := encBits)).prod (const []))

/-- **One ideal call on words**: query the routed ideal channel with `req`, cut the reply at
`limit`, post-process. -/
def idealWord {Y : Type} (req : List Bool) (limit : ℕ) (post : List Bool → Y) :
    FunctionOracleComp (SimOp Sid) Y :=
  (fun raw => post (raw.take limit)) <$> ProbOracleComp.query
    (spec := fun _ : SimOp Sid × List Bool => List Bool) (idealChannel, idealQueryWord req)

theorem idealWord_ppt {X Y : Type} {i : X ↪ List Bool} (out : Y ↪ List Bool)
    (request : X → List Bool) (limit : X → ℕ) (post : List Bool → Y)
    (hr : ComputableInPolyTime request i encBits) (hl : ComputableInPolyTime limit i encUnary)
    (hp : ComputableInPolyTime post encBits out) :
    IsOraclePPTOn i out (fun x => idealWord (Sid := Sid) (request x) (limit x) post) := by
  have h := (IsOraclePPTOn.query_take (Operation := SimOp Sid) idealChannel
    (idealQueryWord_ppt.comp hr) hl).map hp
  refine h.of_eq fun x => ?_
  simp only [idealWord, Functor.map_map, Function.comp_def]

/-- **Ideal calls are word queries**: a lowered ideal call is one `idealWord` with the routed
ideal request word and decoder. -/
theorem simIdeal_word (p : PPTParam 2) (n : Sim.Net (shape p.secParam)) :
    simIdeal sid p n =
      idealWord (routedIdeal.request p.secParam n) p.replyBound
        (routedIdeal.decodeReply p.secParam n) := by
  unfold simIdeal simCall
  rcases n with x | b | w <;>
  · simp only [Encoding.physical, ProbOracleComp.simulate_query,
      QromOT.BatchOT.Global.CertifiedSimLower.replace, Quantum.GlobalPort.stamp,
      Quantum.GlobalPort.onRight]
    rw [qLowerWith_query_inr, Functor.map_map]
    rfl

/-! ## The five ideal calls of a simulator code -/

section Calls
variable (F : SimFetcher Sid) (p : PPTParam 2)

/-- The request word of a call of the routed ideal network at `p`. -/
abbrev idealReq (n : Sim.Net (shape p.secParam)) : List Bool := routedIdeal.request p.secParam n

private theorem interp_ask_map {Y : Type} (n : Sim.Net (shape p.secParam))
    (f : Sim.Answer (batch p.secParam) → Y) :
    simInterp sid F p (f <$> Sim.ask n) =
      idealWord (idealReq p n) p.replyBound (fun raw => f (routedIdeal.decodeReply p.secParam n raw)) := by
  rw [simInterp_map, simInterp_ask, simIdeal_word, idealWord, idealWord, Functor.map_map]

/-- A discarded ideal call. -/
theorem simInterp_discard (n : Sim.Net (shape p.secParam)) :
    simInterp sid F p (do let _ ← Sim.ask n; return ()) =
      idealWord (idealReq p n) p.replyBound (fun _ => ()) := by
  rw [← interp_ask_map sid F p n (fun _ => ())]
  rfl

theorem simInterp_signal (b : OTBackdoor) :
    simInterp sid F p (Sim.signal (S := shape p.secParam) b) =
      idealWord (idealReq p (.inr (.inl b))) p.replyBound (fun _ => ()) :=
  simInterp_discard sid F p _

theorem simInterp_submit (w : ProgrammableRO.Writes (shape p.secParam).Value) :
    simInterp sid F p (Sim.submit (S := shape p.secParam) w) =
      idealWord (idealReq p (.inr (.inr w))) p.replyBound (fun _ => ()) :=
  simInterp_discard sid F p _

theorem simInterp_send (m : (batch p.secParam).Pairs) :
    simInterp sid F p (Sim.send (S := shape p.secParam) m) =
      idealWord (idealReq p (.inl (0, .send m))) p.replyBound (fun _ => ()) >>= fun _ =>
        idealWord (idealReq p (.inr (.inl .deliver))) p.replyBound (fun _ => ()) := by
  unfold Sim.send
  rw [simInterp_bind, simInterp_ask, simIdeal_word, simInterp_signal]
  simp only [idealWord, bind_map_left]

end Calls

/-! ### Status -/

/-- Readiness of one side in a routed status reply word (as the binary `routedReady`): tag of the
ideal half, tag of the backdoor half, then the backdoor reply. -/
def readyWord (sender : Bool) (raw : List Bool) : Bool :=
  raw.headD false && !raw.tail.headD false &&
    readiness sender (readWord backdoorReply .ack raw.tail.tail)

theorem readyWord_ppt (sender : Bool) :
    ComputableInPolyTime (readyWord sender) encBits encBool :=
  let head : ComputableInPolyTime (fun w : List Bool => w.headD false) encBits encBool := headD false
  let rest : ComputableInPolyTime (@List.tail Bool) encBits encBits := tail (encA := encBool)
  bool_and.comp ((bool_and.comp (head.prod (bool_not.comp (head.comp rest)))).prod
    ((decoded_readiness_ppt sender).comp (rest.comp rest)))

/-- The readiness pair `Sim.status` reads from the reply to the backdoor status query. -/
def statusOf {k : ℕ} : Sim.Answer (batch k) → Bool × Bool
  | .inr (.inl (.status st)) => (st.senderReady, st.receiverReady)
  | _ => (false, false)

/-- The readiness pair on the reply word. -/
def statusWord (raw : List Bool) : Bool × Bool := (readyWord true raw, readyWord false raw)

theorem statusWord_ppt : ComputableInPolyTime statusWord encBits (encProd encBool encBool) :=
  (readyWord_ppt true).prod (readyWord_ppt false)

theorem statusWord_exact (k : ℕ) (raw : List Bool) :
    statusWord raw = statusOf (routedIdeal.decodeReply k (.inr (.inl .query)) raw) := by
  have key : ∀ r : OTBackdoorReply,
      (readiness true r, readiness false r) = statusOf (k := k) (.inr (.inl r)) := by
    rintro (_ | _) <;> rfl
  rcases raw with _ | ⟨_ | _, xs⟩
  · rfl
  · rfl
  · rcases xs with _ | ⟨_ | _, ys⟩
    · change (readiness true (readWord backdoorReply .ack []),
        readiness false (readWord backdoorReply .ack [])) =
        statusOf (k := k) (.inr (.inl (readWord backdoorReply .ack [])))
      exact key _
    · change (readiness true (readWord backdoorReply .ack ys),
        readiness false (readWord backdoorReply .ack ys)) =
        statusOf (k := k) (.inr (.inl (readWord backdoorReply .ack ys)))
      exact key _
    · rfl

theorem status_eq (k : ℕ) :
    Sim.status (S := shape k) = statusOf <$> Sim.ask (S := shape k) (.inr (.inl .query)) := by
  unfold Sim.status
  rw [map_eq_bind_pure_comp]
  congr 1
  funext r
  rcases r with _ | ((_ | _) | _) <;> rfl

theorem simInterp_status (F : SimFetcher Sid) (p : PPTParam 2) :
    simInterp sid F p (Sim.status (S := shape p.secParam)) =
      idealWord (idealReq p (.inr (.inl .query))) p.replyBound statusWord := by
  rw [status_eq, interp_ask_map]
  congr 1
  funext raw
  exact (statusWord_exact _ raw).symm

/-- The output `Sim.selected` reads from the reply to the party query. -/
def selectedOf {k : ℕ} : Sim.Answer (batch k) → (batch k).Output
  | .inl (some (.delivered x)) => x
  | _ => 0

/-- The output `Sim.selected` reads from the reply word of the party query. -/
def selectedPost (k : ℕ) (raw : List Bool) : (batch k).Output :=
  selectedOf (routedIdeal.decodeReply k (.inl (1, .query)) raw)

theorem selected_eq (k : ℕ) (σ : (batch k).Choice) :
    Sim.selected (S := shape k) σ =
      (do let _ ← Sim.ask (S := shape k) (.inl (1, .choose σ))
          let _ ← Sim.signal (S := shape k) .deliver
          selectedOf <$> Sim.ask (S := shape k) (.inl (1, .query))) := by
  unfold Sim.selected
  simp only [map_eq_bind_pure_comp]
  congr 1
  funext _
  congr 1
  funext _
  congr 1
  funext r
  rcases r with (_ | (x | _)) | r <;> rfl

section Selected
variable (F : SimFetcher Sid) (p : PPTParam 2)

theorem simInterp_selected (σ : (batch p.secParam).Choice) :
    simInterp sid F p (Sim.selected (S := shape p.secParam) σ) =
      idealWord (idealReq p (.inl (1, .choose σ))) p.replyBound (fun _ => ()) >>= fun _ =>
        idealWord (idealReq p (.inr (.inl .deliver))) p.replyBound (fun _ => ()) >>= fun _ =>
          idealWord (idealReq p (.inl (1, .query))) p.replyBound (selectedPost p.secParam) := by
  rw [selected_eq, simInterp_bind, simInterp_ask, simIdeal_word]
  simp only [simInterp_bind, simInterp_signal, simInterp_map, simInterp_ask, simIdeal_word,
    idealWord, bind_map_left, Functor.map_map]
  rfl

end Selected

/-- The request word of a backdoor call does not depend on the parameter. -/
theorem backdoorRequest_eq (k : ℕ) (b : OTBackdoor) :
    routedIdeal.request k (.inr (.inl b) : Sim.Net (shape k)) =
      true :: false :: word backdoor b := rfl

end QromOT.BatchOT.Grouped.Lattice.FourWay
