import QromOT.Grouped.Certified.Controller.Codec
import QromOT.Grouped.Certified.Compile.Core
import QromOT.Grouped.Certified.Instance.IdealNet
import QromOT.Grouped.Certified.Instance.RealNet
import QromOT.Grouped.Certified.Instance.Setup
import QromOT.Grouped.Certified.Instance.Party

/-! # X3t: the lowered physical calls of the controller

In a simulated branch (`C ≠ univ`) the controller (`Shape.Encoding.controller`) is
`Encoding.serve sid C init step`: every network activation runs a `Sim.Code` program `step q m`
under `Encoding.physical sid C`, which answers address reads by `Encoding.publicRead` and
forwards ideal calls (`Sim.Net`) unchanged. The elementary controller `controllerL` adds the
constant-XOR replacement (`CertifiedSimLower.replace BasisGates.load`), `routeAccess` the stamp
of the access set, and the certificate's `qWordHandleDep` the lowering `qLowerWith` at the
import words `simWords` (routed ideal network, then setup words), the frame `simPos` (no lent
wires, own wires at `Fin.valEmbedding`) and the reply bound.

* `simCall sid p q`: the lowered physical call, for an address (`.inl x`) or an ideal call
  (`.inr n`), at the corruption set `p.corrupted`;
* `simTyped sid p x := simCall sid p (.inl x)` (the typed coherent read), `simIdeal sid p n`;
* `SimFetcher Sid`: fetchers over `SimOp Sid` indexed by `PPTParam 2` (parameter `secParam`);
* `simInterp sid F p code`: `code` with reads by `F.typed p` and ideal calls by `simIdeal`;
  `simInterp_read`: on `Sim.read r` it is `F.interp p r`; `simCall_eq`: for
  `F.typed = simTyped sid` it is the substitution of `simCall`;
* `lower_serve`: a lowered activation of the elementary `serve` machine is `simCall`
  substituted into `step q m` (associativity of substitution).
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
open Turing.MultiTapeTM DepWordInterface
open scoped Classical

variable {Sid : Type} [Global.Session Sid] [DecidableEq Sid] (sid : Sid)

/-- The import words of the controller certificate: routed ideal network, then setup words. -/
abbrev simWords := routedIdeal.sum (setupPort (Sid := Sid)).words

/-- The import lending of the controller certificate. -/
abbrev simLend := DepWordInterface.lendSum (DepWordInterface.lendSum partyPort.lend rawIdeal.lend)
  (setupPort (Sid := Sid)).lend

/-- The wire frame of a network activation: no lent wires, own wires at `Fin.valEmbedding`. -/
abbrev simPos (k : ℕ) : WirePos ((encoding (Sid := Sid) k).Scratch ⊕ Empty) :=
  WirePos.frame (Fin.valEmbedding : (encoding (Sid := Sid) k).Scratch ↪ ℕ) 0
    (Equiv.equivOfIsEmpty Empty (Fin 0))

/-- The word operations of the controller certificate. -/
abbrev SimOp (Sid : Type) [Global.Session Sid] [DecidableEq Sid] : Type :=
  DeviceOperation ⊕ (simWords (Sid := Sid)).Channel

/-- **The lowered physical call** of the elementary controller at `p` (corruption set
`p.corrupted`): an address read or an ideal call, with the constant-XOR replacement, the access
stamp and the lowering of the certificate. -/
def simCall (p : PPTParam 2)
    (q : (shape p.secParam).Address ⊕ Sim.Net (shape p.secParam)) :
    FunctionOracleComp (SimOp Sid)
      (((shape p.secParam).Value ⊕ₒ netSpec (Sim.Net (shape p.secParam))
        (Sim.Answer (batch p.secParam))) q) :=
  qLowerWith ((simWords (Sid := Sid)).atParam p.secParam) (simLend (Sid := Sid) p.secParam)
    (simPos (Sid := Sid) p.secParam) p.replyBound
    (ProbOracleComp.simulate
      (Quantum.GlobalPort.stamp
        (Cslib.Crypto.Protocols.UC.GlobalPort.access (ProgrammableRO.held sid 2)
          ProgrammableRO.Position.party p.corrupted))
      (ProbOracleComp.simulate
        (QromOT.BatchOT.Global.CertifiedSimLower.replace QromOT.BatchOT.Global.BasisGates.load)
        ((encoding (Sid := Sid) p.secParam).physical sid p.corrupted q)))

/-- **X3t: the typed coherent read** of the controller: `publicRead` at the adversary origin,
lowered as the certificate lowers it. -/
def simTyped (p : PPTParam 2) (x : (shape p.secParam).Address) :
    FunctionOracleComp (SimOp Sid) ((shape p.secParam).Value x) :=
  simCall sid p (.inl x)

/-- An ideal-functionality call of the controller, lowered (a word query, `Controller/Ideal`). -/
def simIdeal (p : PPTParam 2) (n : Sim.Net (shape p.secParam)) :
    FunctionOracleComp (SimOp Sid) (Sim.Answer (batch p.secParam)) :=
  simCall sid p (.inr n)

/-- The fetcher type of the controller's coherent reads (index `p`, parameter `p.secParam`). -/
abbrev SimFetcher (Sid : Type) [Global.Session Sid] [DecidableEq Sid] :=
  Fetcher (SimOp Sid) (encPPTParam 2) (fun p : PPTParam 2 => p.secParam)

/-- The physical calls with reads by a fetcher and ideal calls lowered. -/
def simDispatch (F : SimFetcher Sid) (p : PPTParam 2) :
    (q : (shape p.secParam).Address ⊕ Sim.Net (shape p.secParam)) →
      FunctionOracleComp (SimOp Sid)
        (((shape p.secParam).Value ⊕ₒ netSpec (Sim.Net (shape p.secParam))
          (Sim.Answer (batch p.secParam))) q)
  | .inl x => F.typed p x
  | .inr n => simIdeal sid p n

/-- **The interpretation of a simulator code** under a fetcher: reads by `F.typed p`, ideal calls
by `simIdeal sid p`. -/
def simInterp (F : SimFetcher Sid) (p : PPTParam 2) {α : Type} (code : Sim.Code (shape p.secParam) α) :
    FunctionOracleComp (SimOp Sid) α :=
  ProbOracleComp.simulate (simDispatch sid F p) code

section Interp
variable (F : SimFetcher Sid) (p : PPTParam 2) {α β : Type}

theorem simInterp_pure (a : α) : simInterp sid F p (pure a : Sim.Code (shape p.secParam) α) = pure a :=
  rfl

theorem simInterp_bind (c : Sim.Code (shape p.secParam) α) (f : α → Sim.Code (shape p.secParam) β) :
    simInterp sid F p (c >>= f) = simInterp sid F p c >>= fun a => simInterp sid F p (f a) :=
  ProbOracleComp.simulate_bind _ _ _

theorem simInterp_map (g : α → β) (c : Sim.Code (shape p.secParam) α) :
    simInterp sid F p (g <$> c) = g <$> simInterp sid F p c :=
  ProbOracleComp.simulate_map _ _ _

/-- **Reads**: a read program of a simulator code is interpreted by the fetcher. -/
theorem simInterp_read (r : (shape p.secParam).Code α) :
    simInterp sid F p (Sim.read r) = F.interp p r := by
  unfold simInterp Sim.read Fetcher.interp
  rw [ProbOracleComp.simulate_simulate]
  congr 1
  funext x
  exact ProbOracleComp.simulate_query _ _

/-- **Ideal calls**: an ideal call of a simulator code is `simIdeal`. -/
theorem simInterp_ask (n : Sim.Net (shape p.secParam)) :
    simInterp sid F p (Sim.ask n) = simIdeal sid p n :=
  ProbOracleComp.simulate_query _ _

/-- For a fetcher with `typed = simTyped sid`, the dispatch is the lowered physical call. -/
theorem simCall_eq (hF : F.typed = simTyped sid) : simCall sid p = simDispatch sid F p := by
  funext q
  rcases q with x | n
  · change simCall sid p (.inl x) = F.typed p x
    rw [hF]
    rfl
  · rfl

end Interp

/-- **Lowering of a `serve` activation**: lowering, the access stamp and the constant-XOR
replacement are substitutions, so a lowered activation of the elementary `serve` machine is
`simCall` substituted into the simulator code. -/
theorem lower_serve {M : Type} (p : PPTParam 2) (C : Finset (Fin 2)) (init : ProbComp M)
    (step : (shape p.secParam).Schedule → M →
      Sim.Code (shape p.secParam) (Option (shape p.secParam).Message × M))
    (q : (shape p.secParam).Schedule) (m : M) :
    qLowerWith ((simWords (Sid := Sid)).atParam p.secParam) (simLend (Sid := Sid) p.secParam)
      (simPos (Sid := Sid) p.secParam) p.replyBound
      (ProbOracleComp.simulate
        (Quantum.GlobalPort.stamp
          (Cslib.Crypto.Protocols.UC.GlobalPort.access (ProgrammableRO.held sid 2)
            ProgrammableRO.Position.party C))
        (ProbOracleComp.simulate
          (QromOT.BatchOT.Global.CertifiedSimLower.replace QromOT.BatchOT.Global.BasisGates.load)
          ((((encoding (Sid := Sid) p.secParam).serve sid C init step).handle (.inr q)).run m))) =
    (fun r => (Sum.inr r.1, r.2)) <$>
      ProbOracleComp.simulate (simCall sid { p with corrupted := C }) (step q m) := by
  change qLowerWith _ _ _ _ (ProbOracleComp.simulate _ (ProbOracleComp.simulate _
    ((fun r => (Sum.inr r.1, r.2)) <$>
      ProbOracleComp.simulate ((encoding (Sid := Sid) p.secParam).physical sid C) (step q m)))) = _
  unfold qLowerWith simCall qLowerWith
  simp only [ProbOracleComp.simulate_map, ProbOracleComp.simulate_simulate]
  rfl

end QromOT.BatchOT.Grouped.Lattice.FourWay
