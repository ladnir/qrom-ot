import QromOT.Grouped.Certified
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1600000
set_option synthInstance.maxSize 4096
namespace QromOT.BatchOT.Grouped.Lattice.FourWay
open Cslib Cslib.Quantum Cslib.Crypto Cslib.Probability Cslib.Crypto.Protocols.UC Cslib.Crypto.Protocols.UC.Quantum
open Cslib.Crypto.Protocols.UC.Quantum.Computational
open QromOT.BatchOTq QromOT.BatchOT.Grouped.Shape QromOT.BatchOT.Grouped.Shape.Encoding
open FS.Growing FS.Growing.Regev Certified
open Turing.MultiTapeTM DepWordInterface
open scoped Classical

variable {Sid : Type} [Global.Session Sid] [DecidableEq Sid] (sid : Sid)

/-- X2r: the typed coherent read of the lowered honest machine, as `qWordHandleDep` runs it in a
network activation (frame of the scratch register, no lent wires, replies cut at `replyBound`). -/
def honestTyped (a : PPTParam 2 × Fin 2) (x : (shape a.1.secParam).Address) :
    FunctionOracleComp (DeviceOperation ⊕ (setupPort (Sid := Sid)).words.Channel)
      ((shape a.1.secParam).Value x) :=
  qLowerWith ((setupPort (Sid := Sid)).words.atParam a.1.secParam)
    ((setupPort (Sid := Sid)).lend a.1.secParam)
    (WirePos.frame (Fin.valEmbedding : (encoding (Sid := Sid) a.1.secParam).Scratch ↪ ℕ) 0
      (Equiv.equivOfIsEmpty Empty (Fin 0))) a.1.replyBound
    (ProbOracleComp.simulate (Quantum.GlobalPort.component _)
      (ProbOracleComp.simulate
        (QromOT.BatchOT.Global.CertifiedSimLower.replace QromOT.BatchOT.Global.BasisGates.load)
        ((encoding (Sid := Sid) a.1.secParam).read sid a.2 x)))

/-- X2r: the coherent fetcher (needs D0b: `run` must compute the decoder on every measured word). -/
def honestFetch : Fetcher (DeviceOperation ⊕ (setupPort (Sid := Sid)).words.Channel)
    (encProd (encPPTParam 2) (encFinite (Fin 2))) (fun a => a.1.secParam) where
  typed := honestTyped sid
  run := sorry
  ppt := sorry
  exact := sorry

/-- X1g′ (needs D0): the coherent fetcher gathers in the canonical order. -/
theorem honestFetch_gathers (m : ℕ) (e : Fin m ≃ Fin (Fintype.card (Fin m)))
    (he : e = finCongr (Fintype.card_fin m).symm) :
    ∀ (a : PPTParam 2 × Fin 2) {β : Type} (f : Fin m → (shape a.1.secParam).Code β),
      (honestFetch sid).interp a (Reads.gather f) =
        (fun v : Fin (Fintype.card (Fin m)) → β => v ∘ e) <$>
          (honestFetch sid).interp a (Reads.vector (Fintype.card (Fin m)) fun j => f (e.symm j)) :=
  sorry

variable {AQ AR : ℕ → Type} {LA : (k : ℕ) → ℕ → AQ k → Type}
  (external : Presentation (fun k => LA k k) (fun k => netSpec (AQ k) (AR k)))

/-- X2l: a network activation of `realL`, lowered as in `qWordHandleDep`, is the interpretation of
`network` under the coherent fetcher at the active origin. -/
theorem honest_lower (p : PPTParam 2) (q : (shape p.secParam).Schedule)
    (st : (shape p.secParam).Memory) :
    qLowerWith ((setupPort (Sid := Sid)).words.atParam p.secParam)
      ((setupPort (Sid := Sid)).lend p.secParam)
      (WirePos.frame (Fin.valEmbedding : (encoding (Sid := Sid) p.secParam).Scratch ↪ ℕ) 0
        (Equiv.equivOfIsEmpty Empty (Fin 0))) p.replyBound
      (((Quantum.GlobalPort.bindTarget
        ((realL encoding sid setupPort (LA := LA) external partyPort).protocol p.secParam)
        p.secParam p.corrupted).handle (.inr q)).run st) =
    (honestFetch sid).interp (p, active q) (network p.corrupted q st) := sorry

end QromOT.BatchOT.Grouped.Lattice.FourWay
