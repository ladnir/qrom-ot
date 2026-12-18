import QromOT.Grouped.Certified.HonestSlot.CertificateAux.Words
import QromOT.Grouped.Certified.Assembly.Caps

/-! # X5m2 (family): the word activations of the honest machine

* `familyCodec`: the state code of X5m1's `honestMachine G sid w fake` (`honestCodec`).
* `honestImports`, `honestLend`: the caller's imports at the concrete instance
  (party ⊕ routed real network ⊕ stamped setup) and their lending.
* `step G sid w fake external p r s`: the lowered word activation of the certificate
  (`qWordHandleDep`).

Its branches, as word maps (`step_party`, `step_routed_control`, `step_routed_net`, `step_eval`,
`step_program`), by unfolding: party, routed and program activations are `pure`, the evaluation
issues the compiled gate of the decoded state's parameter and keeps the state.
-/
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1600000
set_option synthInstance.maxSize 4096
namespace QromOT.BatchOT.Grouped.Lattice.Certified.HonestCert
open Cslib Cslib.Quantum Cslib.Probability Cslib.Crypto.Protocols.UC Cslib.Crypto.Protocols.UC.Quantum
open Cslib.Crypto.Protocols.UC.Quantum.Computational
open QromOT.BatchOTq QromOT.BatchOT.Grouped.Shape QromOT.BatchOT.Grouped.Shape.Encoding
open QromOT.BatchOT.Grouped.Lattice.FourWay QromOT.BatchOT.Grouped.Lattice.Certified.Seeded
open QromOT.BatchOT.Global.CertifiedGate
open QromOT.BatchOT.Global.CertifiedNetworkPorts (word readWord readWord_word)
open QromOT.BatchOT.Global.CertifiedNetworkCodecs (partyRequest partyReply)
open QromOT.BatchOT.Global.CertifiedPrefix (closedWords emptyLend)
open Turing.MultiTapeTM ComputableInPolyTime
open Cslib.Encoding (encBool undelimit dropDelimited)
open FS.Seeded FS.Growing Direct Gate HonestSlotMachine

variable {Sid : Type} [Global.Session Sid] [DecidableEq Sid]
variable (G : GateCircuit Sid) (sid : Sid) (w : Polynomial ℕ) (fake : Bool)

/-- The state code of the family. -/
def familyCodec : DepQStateCodec (fun k C => honestMachine G sid w fake k C) :=
  fun k _ => honestCodec Sid k

variable {AQ AR : ℕ → Type} {LA : (k : ℕ) → ℕ → AQ k → Type}
  (external : Presentation (fun k => LA k k) (fun k => netSpec (AQ k) (AR k)))

/-- The caller's imports at the concrete instance. -/
abbrev honestImports := Computational.Global.imports
  (source encoding sid setupPort (LA := LA) external partyPort rawReal routedReal)

/-- Their lending. -/
abbrev honestLend := DepWordInterface.lendSum (DepWordInterface.lendSum partyPort.lend
  (realRouted (LA := LA) external partyPort rawReal routedReal).lend) (setupPort (Sid := Sid)).lend

/-- **The lowered word activation** of the certificate. -/
def step (p : PPTParam 0) (r : (honestImports sid external).Channel × List Bool) (s : List Bool) :=
  qWordHandleDep (fun k C => honestMachine G sid w fake k C) closedWords (honestImports sid external)
    emptyLend (honestLend external) (fun _ => Fin.valEmbedding) (familyCodec G sid w fake) p r s

/-! ### The branches -/

section Branches
variable (p : PPTParam 0) (r s : List Bool)

/-- The party request of a word. -/
abbrev partyQuery (k : ℕ) (r : List Bool) : Fin 2 × BatchInput (batch k) :=
  readWord (partyRequest (batch k) (Wire.fields k)) (0, BatchInput.query) r

/-- The party step of a decoded state. -/
abbrev partyOut (k : ℕ) (r s : List Bool) :=
  (stateDecode Sid k s).classical fake (.inl (partyQuery k r))

theorem step_party :
    step G sid w fake external p (.inl (.inl ()), r) s =
      pure (word (partyReply (batch p.secParam) (Wire.fields p.secParam))
          (partyOut (Sid := Sid) fake p.secParam r s).1,
        stateEnc Sid p.secParam (partyOut (Sid := Sid) fake p.secParam r s).2) := rfl

/-- The schedule of a word. -/
abbrev schedQuery (k : ℕ) (t : List Bool) : (shape k).Schedule :=
  readWord (Wire.schedule k) (.read 0) t

/-- The network answer of a decoded state at a schedule word (`classical_network`). -/
def netAns (k : ℕ) (t s : List Bool) : Option (shape k).Message × Lazy.Cache (shape k) :=
  let st := stateDecode Sid k s
  answerWith st.sender st.first st.receiver.choice st.receiver.matrix fake st.replyVal st.payVal
    (Lazy.ask (schedQuery k t) st.clock) st.lazy

/-- The state after a network step at a schedule word. -/
def netState (k : ℕ) (t s : List Bool) : HonestState Sid k :=
  {stateDecode Sid k s with
    clock := Lazy.tick (schedQuery k t) (stateDecode Sid k s).clock
    lazy := (netAns (Sid := Sid) fake k t s).2}

theorem step_routed_net (t : List Bool) :
    step G sid w fake external p (.inl (.inr ()), true :: t) s =
      pure (true :: word (Wire.realReply p.secParam) (netAns (Sid := Sid) fake p.secParam t s).1,
        stateEnc Sid p.secParam (netState (Sid := Sid) fake p.secParam t s)) := by
  have h : step G sid w fake external p (.inl (.inr ()), true :: t) s =
      pure (Wire.routedReal.reply p.secParam (.inr (schedQuery p.secParam t))
          ((stateDecode Sid p.secParam s).classical fake (.inr (.inr (schedQuery p.secParam t)))).1,
        stateEnc Sid p.secParam ((stateDecode Sid p.secParam s).classical fake
          (.inr (.inr (schedQuery p.secParam t)))).2) := rfl
  rw [h, HonestState.classical_network]
  rfl

theorem step_routed_control (h : r.headD false = false) :
    step G sid w fake external p (.inl (.inr ()), r) s =
      pure (false :: word (partyReply (batch p.secParam) (Wire.fields p.secParam)) none,
        stateEnc Sid p.secParam (stateDecode Sid p.secParam s)) := by
  rcases r with _ | ⟨_ | _, t⟩
  · rfl
  · rfl
  · simp at h

/-- The programming step of a decoded state. -/
abbrev programOut (k : ℕ) (r s : List Bool) :=
  CacheList.program (Global.CertifiedSetupWords.originDecode Sid (undelimit r))
    (SetupWords.writesDecode setupEntry k (dropDelimited r)) (stateDecode Sid k s).cache

theorem step_program :
    step G sid w fake external p (.inr true, r) s =
      pure (encBool (programOut (Sid := Sid) p.secParam r s).1,
        stateEnc Sid p.secParam {stateDecode Sid p.secParam s with
          cache := (programOut (Sid := Sid) p.secParam r s).2}) := rfl

theorem step_eval :
    step G sid w fake external p (.inr false, r) s =
      (fun _ => (([] : List Bool), stateEnc Sid p.secParam (stateDecode Sid p.secParam s))) <$>
        qLowerWith (closedWords.atParam p.secParam) (emptyLend p.secParam)
          (WirePos.frame (Fin.valEmbedding : Fin (w.eval p.secParam) ↪ ℕ)
            (gateInput Sid ((stateDecode Sid p.secParam s).param sid) +
              gateOutput ((stateDecode Sid p.secParam s).param sid)) (Equiv.refl _)) p.replyBound
          ((compile G ((stateDecode Sid p.secParam s).param sid)).issue (w.eval p.secParam)) := by
  have h : step G sid w fake external p (.inr false, r) s =
      (fun result : Unit × HonestState Sid p.secParam =>
          (([] : List Bool), stateEnc Sid p.secParam result.2)) <$>
        qLowerWith (closedWords.atParam p.secParam) (emptyLend p.secParam)
          (WirePos.frame (Fin.valEmbedding : Fin (w.eval p.secParam) ↪ ℕ)
            (gateInput Sid ((stateDecode Sid p.secParam s).param sid) +
              gateOutput ((stateDecode Sid p.secParam s).param sid)) (Equiv.refl _)) p.replyBound
          ((compile G ((stateDecode Sid p.secParam s).param sid)).issue (w.eval p.secParam) >>=
            fun _ => pure ((), stateDecode Sid p.secParam s)) := rfl
  rw [h, qLowerWith_bind]
  simp only [qLowerWith_pure, bind_pure_comp, Functor.map_map]

end Branches

end QromOT.BatchOT.Grouped.Lattice.Certified.HonestCert
