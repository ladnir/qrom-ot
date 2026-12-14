import EchoOT.BatchOT.Global.M6SimQPTCorrectionPipeline

/-! # The delivered receiver correction payload is one strict sparse scan -/

noncomputable section
set_option backward.isDefEq.respectTransparency false
namespace EchoOT.BatchOT.Global.M6SimQPT

open Cslib Cslib.Quantum Cslib.Probability Cslib.Crypto.Protocols.UC.Quantum
open Turing.MultiTapeTM
open EchoOT.BatchOTq Compact
open M6NetworkPorts M6HonestQPTOrder M6HonestQPTSparse

variable {α Ch : Type} [DecidableEq Ch] {i : α ↪ List Bool} {P : α → Params}

def correctionPayloadStage (code : (a : α) → BitCode (CorrectionResult (P a)))
    (mem : (a : α) → ReceiverCore.Memory (P a)) (f5 : (a : α) → (P a).Flight5)
    (v : (a : α) → (P a).Output) (d : (a : α) → (P a).Table)
    (read : (a : α) → (x : (P a).Addr) → FunctionOracleComp (DeviceOperation ⊕ Ch) ((P a).Val x))
    (primitive : α → List Bool → List (List Bool) →
      FunctionOracleComp (DeviceOperation ⊕ Ch) (List Bool))
    (hread : ∀ a x (trace : List (Entry (P a))),
      primitive a (addrWord x) (trace.map entryWord) = (fun y => entryWord ⟨x,y⟩) <$> read a x)
    (ha : ComputableInPolyTime
      (fun a => (readOrder (receiverOutCells (mem a).r (mem a).ζ (f5 a))).map addrWord) i (encList encBits))
    (hp : IsOraclePPTOn (encProd i (encProd encBits (encList encBits))) encBits
      (fun x : α × List Bool × List (List Bool) => primitive x.1 x.2.1 x.2.2))
    (hw : ComputableInPolyTime (fun a => bits (P a).Addr + (P a).w) i encUnary)
    (hlen : ∀ a x t y, y ∈ OracleComp.support (primitive a x t) →
      y.length = bits (P a).Addr + (P a).w)
    (pack : α × List (List Bool) → List Bool)
    (packPPT : ComputableInPolyTime pack (encProd i (encList encBits)) encBits)
    (packExact : ∀ a (t : List (Entry (P a))),
      pack (a,t.map entryWord) = word (code a) (correctionPayload (mem a) (f5 a) (v a) (table (d a) t))) :
    WordStage i code (fun a => (fun t => correctionPayload (mem a) (f5 a) (v a) (table (d a) t)) <$>
      readTape (read a) (readOrder (receiverOutCells (mem a).r (mem a).ζ (f5 a))) []) := by
  let xs a := readOrder (receiverOutCells (mem a).r (mem a).ζ (f5 a))
  let stage := sparseStage (fun a => (xs a).map addrWord) (fun _ => []) primitive
  have hstage := sparseStage_ppt (fun a => (xs a).map addrWord) (fun _ => []) primitive ha
    (ComputableInPolyTime.const []) hp hw hlen
  exact {
    run a := (fun t => pack (a,t)) <$> stage a
    ppt := hstage.map_with (f := fun a t => pack (a,t)) packPPT
    exact a := by
      have h := sparseStage_exact xs (fun _ => []) read primitive hread a
      rw [show stage a = List.map entryWord <$> readTape (read a) (xs a) [] from h,
        Functor.map_map,Functor.map_map]
      exact congrArg (fun f => f <$> readTape (read a) (xs a) []) (funext (packExact a)) }

end EchoOT.BatchOT.Global.M6SimQPT
