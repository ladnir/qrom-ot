import QromOT.Grouped.Certified.Sender.CertificateAux.Words

/-! # X4m2 (family): the certified sender family and its word activations

* `senderFamily G sid w k C`: X4m1's `senderMachine G sid w 0 k C` with the initial state of the
  certified boot at the empty word (`bootFrom Sid k []`); the handles are X4m1's, verbatim. Its
  state code is `senderCodec` (`familyCodec`).
* `senderImports`, `senderLend`: the caller's imports at the concrete instance
  (party ⊕ routed real network ⊕ stamped setup) and their lending.
* `step G sid w external p r s`: the lowered word activation of the certificate (`qWordHandleDep`).

Its five branches, as word maps (`step_party`, `step_routed_party`, `step_routed_net`,
`step_eval`, `step_program`), all by unfolding: party, routed and program activations are
`pure`, the evaluation issues the compiled gate of the decoded state's parameter and keeps the
state.
-/
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1600000
set_option synthInstance.maxSize 4096
namespace QromOT.BatchOT.Grouped.Lattice.Certified.SenderCert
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
open FS.Seeded FS.Growing Direct Gate SenderMachine

variable {Sid : Type} [Global.Session Sid] [DecidableEq Sid]
variable (G : GateCircuit Sid) (sid : Sid) (w : Polynomial ℕ)

/-- **The certified sender family**: X4m1's machine, initialized at the boot of the empty word. -/
def senderFamily (k : ℕ) (C : Finset (Fin 0)) :
    QMachine (Fin (w.eval k)) (fun _ : Empty => Empty) OracleSpec.empty
      (encoding (Sid := Sid) k).XL (XR (shape k) Sid) :=
  {senderMachine G sid w 0 k C with init := pure (bootFrom Sid k [])}

/-- The state code of the family. -/
def familyCodec : DepQStateCodec (senderFamily G sid w) := fun k _ => senderCodec Sid k

variable {AQ AR : ℕ → Type} {LA : (k : ℕ) → ℕ → AQ k → Type}
  (external : Presentation (fun k => LA k k) (fun k => netSpec (AQ k) (AR k)))

/-- The caller's imports at the concrete instance. -/
abbrev senderImports := Computational.Global.imports
  (source encoding sid setupPort (LA := LA) external partyPort rawReal routedReal)

/-- Their lending. -/
abbrev senderLend := DepWordInterface.lendSum (DepWordInterface.lendSum partyPort.lend
  (realRouted (LA := LA) external partyPort rawReal routedReal).lend) (setupPort (Sid := Sid)).lend

/-- **The lowered word activation** of the certificate. -/
def step (p : PPTParam 0) (r : (senderImports sid external).Channel × List Bool) (s : List Bool) :=
  qWordHandleDep (senderFamily G sid w) closedWords (senderImports sid external) emptyLend
    (senderLend external) (fun _ => Fin.valEmbedding) (familyCodec G sid w) p r s

/-! ### The branches -/

section Branches
variable (p : PPTParam 0) (r s : List Bool)

/-- The party request of a word. -/
abbrev partyQuery (k : ℕ) (r : List Bool) : Fin 2 × BatchInput (batch k) :=
  readWord (partyRequest (batch k) (Wire.fields k)) (0, BatchInput.query) r

/-- The party step of a decoded state. -/
abbrev partyOut (k : ℕ) (r s : List Bool) :=
  party {0} (partyQuery k r).1 (partyQuery k r).2 (stateDecode Sid k s).memory

theorem step_party :
    step G sid w external p (.inl (.inl ()), r) s =
      pure (word (partyReply (batch p.secParam) (Wire.fields p.secParam))
          (partyOut (Sid := Sid) p.secParam r s).1,
        stateEnc Sid p.secParam {stateDecode Sid p.secParam s with
          memory := (partyOut (Sid := Sid) p.secParam r s).2}) := rfl

/-- The network step of a decoded state at a schedule word. -/
abbrev netOut (k : ℕ) (r s : List Bool) :=
  networkAt ((stateDecode Sid k s).view sid).table {0} (readWord (Wire.schedule k) (.read 0) r)
    (stateDecode Sid k s).memory

theorem step_routed_net (t : List Bool) :
    step G sid w external p (.inl (.inr ()), true :: t) s =
      pure (true :: word (Wire.realReply p.secParam) (netOut sid p.secParam t s).1,
        stateEnc Sid p.secParam {stateDecode Sid p.secParam s with
          memory := (netOut sid p.secParam t s).2}) := rfl

theorem step_routed_party (h : r.headD false = false) :
    step G sid w external p (.inl (.inr ()), r) s =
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
    step G sid w external p (.inr true, r) s =
      pure (encBool (programOut (Sid := Sid) p.secParam r s).1,
        stateEnc Sid p.secParam {stateDecode Sid p.secParam s with
          cache := (programOut (Sid := Sid) p.secParam r s).2}) := rfl

theorem step_eval :
    step G sid w external p (.inr false, r) s =
      (fun _ => (([] : List Bool), stateEnc Sid p.secParam (stateDecode Sid p.secParam s))) <$>
        qLowerWith (closedWords.atParam p.secParam) (emptyLend p.secParam)
          (WirePos.frame (Fin.valEmbedding : Fin (w.eval p.secParam) ↪ ℕ)
            (gateInput Sid ((stateDecode Sid p.secParam s).param sid) +
              gateOutput ((stateDecode Sid p.secParam s).param sid)) (Equiv.refl _)) p.replyBound
          ((compile G ((stateDecode Sid p.secParam s).param sid)).issue (w.eval p.secParam)) := by
  have h : step G sid w external p (.inr false, r) s =
      (fun result : Unit × SenderState Sid p.secParam => (([] : List Bool), stateEnc Sid p.secParam result.2)) <$>
        qLowerWith (closedWords.atParam p.secParam) (emptyLend p.secParam)
          (WirePos.frame (Fin.valEmbedding : Fin (w.eval p.secParam) ↪ ℕ)
            (gateInput Sid ((stateDecode Sid p.secParam s).param sid) +
              gateOutput ((stateDecode Sid p.secParam s).param sid)) (Equiv.refl _)) p.replyBound
          ((compile G ((stateDecode Sid p.secParam s).param sid)).issue (w.eval p.secParam) >>=
            fun _ => pure ((), stateDecode Sid p.secParam s)) := rfl
  rw [h, qLowerWith_bind]
  simp only [qLowerWith_pure, bind_pure_comp, Functor.map_map]

end Branches

end QromOT.BatchOT.Grouped.Lattice.Certified.SenderCert
