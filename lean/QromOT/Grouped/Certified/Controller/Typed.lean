import QromOT.Grouped.Certified.Controller.TypedAux.Machine

/-! # X3t: the typed coherent read of the controller and the lowering of `Sim.Code`

The controller analogue of X2t (`Honest/Typed.lean`). `simTyped sid p x` (`TypedAux/Call.lean`)
is the read of address `x` as the elementary controller `controllerL encoding sid` performs it in
a simulated branch at `p`: `Encoding.publicRead` at the adversary origin, constant-XOR loads
replaced by X flips, the access stamp of `p.corrupted`, lowered by `qLowerWith` at the import
words `simWords`, frame `simPos` (no lent wires, own wires `Fin.valEmbedding`) and reply bound
`p.replyBound`. Ideal-functionality calls are lowered to word queries (`Controller/Ideal.lean`).

`simInterp sid F p code` interprets a simulator code (`Sim.Code`): reads by the fetcher
(`simInterp_read`: on `Sim.read r` it is `F.interp p r`), ideal calls by `simIdeal`.

**`sim_lower`** (fetcher form, `sim_lower_passive`, `sim_lower_single`): for every fetcher with
`F.typed = simTyped sid`, a lowered network activation of the routed elementary controller in a
simulated branch is `simInterp` of the corresponding simulator code (`Sim.honest` at `∅`,
`Sim.single C` at `C ≠ ∅, univ`). Lowering, the stamp and the replacement are substitutions, so
this is associativity of substitution (`lower_serve`).

**Word level** (the shape consumed by X3h0, X3h1, X3h2): `passive_step` and `single_step` rewrite
the certificate's word activation `ControllerStep` (codec `controllerCodec`, own wires
`Fin.valEmbedding`, export `routedReal`/`rawReal`, imports `routedIdeal`/`rawIdeal`/`setupPort`)
at `{p with corrupted := C}` to `simStepWord`: decode the routed request; a party input replies
`none`; a schedule `q` runs `simInterp … (step q m)` on the decoded state `m`.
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
open QromOT.BatchOT.Global.CertifiedNetworkPorts (word readWord)
open SimState (simMemoryCode)

variable {Sid : Type} [Global.Session Sid] [DecidableEq Sid] (sid : Sid)

/-! ## `sim_lower`: the typed activations -/

/-- **X3t `sim_lower`, `C = ∅`**: a lowered network activation of the routed elementary
controller is the interpretation of `Sim.honest`. -/
theorem sim_lower_passive (F : SimFetcher Sid) (hF : F.typed = simTyped sid) (p : PPTParam 2)
    (q : (shape p.secParam).Schedule) (m : (shape p.secParam).Memory) :
    qLowerWith ((simWords (Sid := Sid)).atParam p.secParam) (simLend (Sid := Sid) p.secParam)
      (simPos (Sid := Sid) p.secParam) p.replyBound
      ((((Quantum.GlobalPort.routeAccess (controllerL (encoding (Sid := Sid)) sid p.secParam))
        p.secParam ∅).handle (.inr q)).run m) =
    (fun r => (Sum.inr r.1, r.2)) <$>
      simInterp sid F { p with corrupted := ∅ } (Sim.honest q m) := by
  rw [simInterp, ← simCall_eq sid F _ hF]
  exact lower_serve sid p ∅ _ Sim.honest q m

/-- **X3t `sim_lower`, `C ≠ ∅, univ`**: a lowered network activation of the routed elementary
controller, on the state cast to `Sim.Memory`, is the interpretation of `Sim.single C`. -/
theorem sim_lower_single (F : SimFetcher Sid) (hF : F.typed = simTyped sid) (p : PPTParam 2)
    (C : Finset (Fin 2)) (hu : C ≠ Finset.univ) (h0 : C ≠ ∅)
    (q : (shape p.secParam).Schedule) (m : Sim.Memory (shape p.secParam)) :
    qLowerWith ((simWords (Sid := Sid)).atParam p.secParam) (simLend (Sid := Sid) p.secParam)
      (simPos (Sid := Sid) p.secParam) p.replyBound
      ((((Quantum.GlobalPort.routeAccess (controllerL (encoding (Sid := Sid)) sid p.secParam))
        p.secParam C).handle (.inr q)).run (cast (state_single sid p.secParam C hu h0).symm m)) =
    (fun r => (Sum.inr r.1, cast (state_single sid p.secParam C hu h0).symm r.2)) <$>
      simInterp sid F { p with corrupted := C } (Sim.single C q m) := by
  rw [run_of_eq (machine_single sid p.secParam C hu h0), qLowerWith_map, simInterp,
    ← simCall_eq sid F _ hF]
  have h := lower_serve sid p C (Sim.init (enc p.secParam) (key p.secParam) (shape p.secParam))
    (Sim.single C) q m
  simp only [cast_cast, cast_eq]
  erw [h, Functor.map_map]

/-! ## Word level -/

/-- **The word activation of a simulated branch**, typed: decode the routed request; a party
input replies `none` and keeps the state; a schedule `q` runs `run q m` on the decoded state. -/
def simStepWord {M : Type} (code : BitCode M) (dflt : M) (k : ℕ)
    (run : (shape k).Schedule → M →
      FunctionOracleComp (SimOp Sid) (Option (shape k).Message × M))
    (req : Unit × List Bool) (s : List Bool) :
    FunctionOracleComp (SimOp Sid) (List Bool × List Bool) :=
  match routedReal.decodeQuery k req.1 req.2 with
  | .inl x => pure (routedReal.reply k (.inl x) (.inl none), word code (readWord code dflt s))
  | .inr q => (fun r => (routedReal.reply k (.inr q) (.inr r.1), word code r.2)) <$>
      run q (readWord code dflt s)

variable {AQ AR : ℕ → Type} {LA : (k : ℕ) → ℕ → AQ k → Type}
  (external : Presentation (fun k => LA k k) (fun k => netSpec (AQ k) (AR k)))

/-- **Word activation at `C = ∅`** (for X3h0). -/
theorem passive_step (F : SimFetcher Sid) (hF : F.typed = simTyped sid) (p : PPTParam 2)
    (req : Unit × List Bool) (s : List Bool) :
    ControllerStep encoding sid setupPort external partyPort rawReal rawIdeal routedReal
        routedIdeal (fun _ => Fin.valEmbedding) { p with corrupted := ∅ } req s =
      simStepWord (State.memoryCode p.secParam) (State.memoryDefault.val p.secParam) p.secParam
        (fun q m => simInterp sid F { p with corrupted := ∅ } (Sim.honest q m)) req s := by
  unfold ControllerStep qWordHandleDep qWordHandle
  dsimp only
  rw [codec_empty_decode]
  unfold simStepWord
  generalize routedReal.decodeQuery p.secParam req.1 req.2 = q
  rcases q with x | q
  · change (fun result => ((routedReal.reply p.secParam (.inl x)) result.1,
      (controllerCodec encoding sid p.secParam ∅).enc result.2)) <$> pure (.inl none, _) = _
    rw [map_pure, codec_empty_enc]
  · have h := sim_lower_passive sid F hF p q
      (readWord (State.memoryCode p.secParam) (State.memoryDefault.val p.secParam) s)
    refine (congrArg (fun z => (fun result => ((routedReal.reply p.secParam (.inr q)) result.1,
      (controllerCodec encoding sid p.secParam ∅).enc result.2)) <$> z) h).trans ?_
    rw [Functor.map_map]
    simp only [codec_empty_enc]

/-- **Word activation at `C ≠ ∅, univ`** (for X3h1 at `{1}`, X3h2 at `{0}`). -/
theorem single_step (F : SimFetcher Sid) (hF : F.typed = simTyped sid) (p : PPTParam 2)
    (C : Finset (Fin 2)) (hu : C ≠ Finset.univ) (h0 : C ≠ ∅)
    (req : Unit × List Bool) (s : List Bool) :
    ControllerStep encoding sid setupPort external partyPort rawReal rawIdeal routedReal
        routedIdeal (fun _ => Fin.valEmbedding) { p with corrupted := C } req s =
      simStepWord (simMemoryCode p.secParam) (simMemoryCodeX3.dflt.val p.secParam) p.secParam
        (fun q m => simInterp sid F { p with corrupted := C } (Sim.single C q m)) req s := by
  unfold ControllerStep qWordHandleDep qWordHandle
  dsimp only
  rw [run_of_eq (machine_single sid p.secParam C hu h0), qLowerWith_map, Functor.map_map]
  erw [codec_single_decode sid p.secParam C hu h0]
  unfold simStepWord
  generalize routedReal.decodeQuery p.secParam req.1 req.2 = q
  rcases q with x | q
  · change (fun r => ((routedReal.reply p.secParam (.inl x)) r.1,
      (controllerCodec encoding sid p.secParam C).enc
        (cast (state_single sid p.secParam C hu h0).symm r.2))) <$> pure (.inl none, _) = _
    rw [map_pure, codec_single_enc sid p.secParam C hu h0]
  · have h := lower_serve sid p C (Sim.init (enc p.secParam) (key p.secParam) (shape p.secParam))
      (Sim.single C) q
      (readWord (simMemoryCode p.secParam) (simMemoryCodeX3.dflt.val p.secParam) s)
    rw [simCall_eq sid F _ hF] at h
    refine (congrArg (fun z => (fun r => ((routedReal.reply p.secParam (.inr q)) r.1,
      (controllerCodec encoding sid p.secParam C).enc
        (cast (state_single sid p.secParam C hu h0).symm r.2))) <$> z) h).trans ?_
    rw [Functor.map_map]
    simp only [codec_single_enc sid p.secParam C hu h0]
    rfl

end QromOT.BatchOT.Grouped.Lattice.FourWay
