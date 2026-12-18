import QromOT.Grouped.Certified.Controller.Init
import QromOT.Grouped.Certified.Honest.Side

/-! # X3e: the side fields of the controller certificate

The fields of `ControllerCertL` (`Lowered.lean`) that do not depend on the compiled handler, for
the codec `controllerCodec E sid` (`Controller/Codec.lean`):

* `controller_normalize` (field `normalize`): `finite_cases` on the corruption set; at each `C`
  the codec re-encodes through `readWord` of the state code of that branch
  (`codec_normalize_univ`, `_empty`, `_zero`, `_one`), so `CertifiedPartyUniform.normalize_ppt`
  applies with that code's validation and default word;
* `controller_lendCard` (field `lendCard`, at `FourWay.partyPort`, `FourWay.rawReal`,
  `FourWay.routedReal`): the routed real port lends no wires;
* `controllerGrowth`, `controllerGrowth_poly`, `controller_preserve` (fields `growth`,
  `growth_poly`, `preserve`): growth `0`, every state word has the fixed width `stateWidth k C`
  (`codec_width`);
* `controller_elementary` (field `elementary`): the unlowered controller issues only lowerable
  requests (the mailbox is pure; `serve` runs `Sim.honest`/`Sim.single` through `physical`, whose
  `publicRead` is load–evaluate–measure–unload and whose ideal calls are imports,
  `publicRead_lowerable`, `physical_lowerable`), so the lowered machine is elementary
  (`CertifiedSimLowerController.machine_elementary`), and the access stamp only renames imports
  (`stamp_elementary`).
-/
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1600000
set_option synthInstance.maxSize 4096

namespace QromOT.BatchOT.Grouped.Lattice.Certified
open Cslib Cslib.Quantum Cslib.Crypto Cslib.Crypto.Protocols.UC Cslib.Crypto.Protocols.UC.Quantum
open Cslib.Crypto.Protocols.UC.Quantum.Computational
open Cslib.Crypto.Protocols.UC.GlobalPort (Stamped Inside Caller)
open QromOT.BatchOTq QromOT.BatchOT.Grouped.Shape QromOT.BatchOT.Grouped.Shape.Encoding
open FS.Growing FS.Growing.Regev
open QromOT.BatchOT.Global
open CertifiedNetworkPorts (word readWord)
open OracleComp (QueriesSatisfy)
open Turing.MultiTapeTM
open FourWay.SimState (mailCode simMemoryCode)

variable {Sid : Type} (E : ∀ k, (shape k).Encoding Sid) (sid : Sid)

/-! ## `normalize` -/

section Normalize

theorem readWord_transfer' {X Y : Type} (c : BitCode X) (e : Y ≃ X) (f : Y) (w : List Bool) :
    readWord (c.transfer e) f w = e.symm (readWord c (e f) w) := by
  unfold readWord
  change (if h : w.length = c.width then _ else f) = _
  split
  · change ((c.dec _).map e.symm).getD f = _
    conv_lhs => rw [← e.symm_apply_apply f]
    rw [Option.getD_map]
    rfl
  · simp

/-- Re-encoding through a cast transfer is re-encoding in the underlying code. -/
theorem norm_transfer {X Y : Type} (c : BitCode X) (h : Y = X) (f : Y) (w : List Bool) :
    word (c.transfer (Equiv.cast h)) (readWord (c.transfer (Equiv.cast h)) f w) =
      word c (readWord c (cast h f) w) := by
  rw [readWord_transfer', FourWay.Wire.word_transfer, Equiv.apply_symm_apply, Equiv.cast_apply]

/-- `enc ∘ decode` of `controllerCodec` is re-encoding in `stateCodeAt`. -/
theorem codec_normalize (k : ℕ) (C : Finset (Fin 2)) (w : List Bool) :
    (controllerCodec E sid k C).enc ((controllerCodec E sid k C).decode w) =
      word (stateCodeAt k C) (readWord (stateCodeAt k C) (stateDefaultAt k C) w) := by
  change word (codeAt E sid k C) (readWord (codeAt E sid k C) (controllerDefault E sid k C) w) = _
  rw [codeAt, norm_transfer, controllerDefault, cast_cast, cast_eq]

theorem codec_normalize_univ (k : ℕ) (w : List Bool) :
    (controllerCodec E sid k Finset.univ).enc ((controllerCodec E sid k Finset.univ).decode w) =
      word (mailCodeX3.code k) (readWord (mailCodeX3.code k) (mailCodeX3.dflt.val k) w) := by
  rw [codec_normalize]
  simp only [stateCodeAt, stateDefaultAt, ↓reduceDIte]
  rw [norm_transfer, cast_cast, cast_eq]
  rfl

theorem codec_normalize_empty (k : ℕ) (w : List Bool) :
    (controllerCodec E sid k ∅).enc ((controllerCodec E sid k ∅).decode w) =
      word (memoryCodeX2.code k) (readWord (memoryCodeX2.code k) (memoryCodeX2.dflt k) w) := by
  rw [codec_normalize]
  simp only [stateCodeAt, stateDefaultAt, empty_ne_univ, ↓reduceDIte]
  rw [norm_transfer, cast_cast, cast_eq]
  rfl

theorem codec_normalize_zero (k : ℕ) (w : List Bool) :
    (controllerCodec E sid k {0}).enc ((controllerCodec E sid k {0}).decode w) =
      word (simMemoryCodeX3.code k)
        (readWord (simMemoryCodeX3.code k) (simMemoryCodeX3.dflt.val k) w) := by
  rw [codec_normalize]
  simp only [stateCodeAt, stateDefaultAt, zero_ne_univ, zero_ne_empty, ↓reduceDIte]
  rw [norm_transfer, cast_cast, cast_eq]
  rfl

theorem codec_normalize_one (k : ℕ) (w : List Bool) :
    (controllerCodec E sid k {1}).enc ((controllerCodec E sid k {1}).decode w) =
      word (simMemoryCodeX3.code k)
        (readWord (simMemoryCodeX3.code k) (simMemoryCodeX3.dflt.val k) w) := by
  rw [codec_normalize]
  simp only [stateCodeAt, stateDefaultAt, one_ne_univ, one_ne_empty, ↓reduceDIte]
  rw [norm_transfer, cast_cast, cast_eq]
  rfl

/-- One branch of `normalize` from a validated code with a default word. -/
theorem normalize_branch {X : ℕ → Type} (c : ∀ k, BitCode (X k)) (dflt : ∀ k, X k)
    (valid : CertifiedPartyUniform.HasValidation c)
    (dflt_ppt : ComputableInPolyTime (fun k => word (c k) (dflt k)) encUnary encBits)
    (C : Finset (Fin 2))
    (h : ∀ k w, (controllerCodec E sid k C).enc ((controllerCodec E sid k C).decode w) =
      word (c k) (readWord (c k) (dflt k) w)) :
    ComputableInPolyTime
      (fun x : PPTParam 2 × List Bool =>
        (controllerCodec E sid x.1.secParam C).enc
          ((controllerCodec E sid x.1.secParam C).decode x.2))
      (encProd (encPPTParam 2) encBits) encBits := by
  have hk : ComputableInPolyTime (fun p : PPTParam 2 => p.secParam) (encPPTParam 2) encUnary := by
    fun_prop
  have hp : ComputableInPolyTime (fun x : PPTParam 2 × List Bool => (x.1.secParam, x.2))
      (encProd (encPPTParam 2) encBits) CertifiedPartyUniform.encSizedWord :=
    (hk.comp (ComputableInPolyTime.fst _ _)).prod (ComputableInPolyTime.snd _ _)
  refine ((CertifiedPartyUniform.normalize_ppt c dflt valid dflt_ppt).comp hp).of_enc_eq
    fun x => ?_
  rw [h]
  rfl

/-- **Field `normalize`** of the controller certificate with codec `controllerCodec E sid`. -/
theorem controller_normalize : ComputableInPolyTime
    (fun x : PPTParam 2 × List Bool =>
      (controllerCodec E sid x.1.secParam x.1.corrupted).enc
        ((controllerCodec E sid x.1.secParam x.1.corrupted).decode x.2))
    (encProd (encPPTParam 2) encBits) encBits := by
  have cases : ∀ C : Finset (Fin 2), C = ∅ ∨ C = {0} ∨ C = {1} ∨ C = Finset.univ := by decide
  have hc (C : Finset (Fin 2)) : ComputableInPolyTime
      (fun x : PPTParam 2 × List Bool =>
        (controllerCodec E sid x.1.secParam C).enc
          ((controllerCodec E sid x.1.secParam C).decode x.2))
      (encProd (encPPTParam 2) encBits) encBits := by
    rcases cases C with rfl | rfl | rfl | rfl
    · exact normalize_branch E sid memoryCodeX2.code memoryCodeX2.dflt memoryCodeX2.valid
        memoryCodeX2.dflt_ppt ∅ (codec_normalize_empty E sid)
    · exact normalize_branch E sid simMemoryCodeX3.code simMemoryCodeX3.dflt.val
        simMemoryCodeX3.valid simMemoryCodeX3.dflt.ppt {0} (codec_normalize_zero E sid)
    · exact normalize_branch E sid simMemoryCodeX3.code simMemoryCodeX3.dflt.val
        simMemoryCodeX3.valid simMemoryCodeX3.dflt.ppt {1} (codec_normalize_one E sid)
    · exact normalize_branch E sid mailCodeX3.code mailCodeX3.dflt.val mailCodeX3.valid
        mailCodeX3.dflt.ppt Finset.univ (codec_normalize_univ E sid)
  have htag : ComputableInPolyTime (fun x : PPTParam 2 × List Bool => x.1.corrupted)
      (encProd (encPPTParam 2) encBits) (encFinite (Finset (Fin 2))) := by fun_prop
  exact ComputableInPolyTime.finite_cases htag hc

end Normalize

/-! ## `growth` and `preserve` -/

/-- **Field `growth`**: the encoded controller state never grows. -/
def controllerGrowth : PPTParam 2 → List Bool → ℕ := fun _ _ => 0

/-- **Field `growth_poly`.** -/
theorem controllerGrowth_poly : PolyBounded
    (fun pair : PPTParam 2 × List Bool => (encProd (encPPTParam 2) encBits pair).length)
    (fun pair => controllerGrowth pair.1 pair.2) :=
  PolyBounded.const 0

section Preserve

variable (port : SetupPort E)
  {AQ AR : ℕ → Type} {LA : (k : ℕ) → ℕ → AQ k → Type}
  (external : Presentation (fun k => LA k k) (fun k => netSpec (AQ k) (AR k)))
  (party : PartyPort) (raw : RawPort realNetwork) (iraw : RawPort idealNetwork)
  (rwords : DepWordInterface (fun k => netSpec
    (RoutedNetQ 2 (BatchInput (batch k)) (shape k).Schedule)
    (RoutedNetR (OTOutput (batch k).Output) (Option (shape k).Message))))
  (iwords : DepWordInterface (fun k => netSpec
    (RoutedNetQ 2 (BatchInput (batch k)) (Sim.Back (shape k)))
    (RoutedNetR (OTOutput (batch k).Output) Sim.Reply)))
  (own : ∀ k, WirePos ((E k).Scratch))

/-- **Field `preserve`** with growth `controllerGrowth` (fixed width), for every port and wire
position field `own`. -/
theorem controller_preserve (p : PPTParam 2)
    (request : (realRouted (LA := LA) external party raw rwords).words.Channel × List Bool)
    (s : ((Quantum.GlobalPort.routeAccess (controllerL E sid p.secParam)) p.secParam
      p.corrupted).State) :
    ∀ result ∈ OracleComp.support
      (ControllerStep E sid port external party raw iraw rwords iwords own p request
        ((controllerCodec E sid p.secParam p.corrupted).enc s)),
      result.2.length ≤
        ((controllerCodec E sid p.secParam p.corrupted).enc s).length +
          controllerGrowth p request.2 := by
  intro result h
  exact Nat.le_add_right_of_le (HonestQPTSize.preserve_fixed
    ((idealRouted (LA := LA) external party iraw iwords).words.sum port.words)
    (realRouted (LA := LA) external party raw rwords).words
    (DepWordInterface.lendSum (idealRouted (LA := LA) external party iraw iwords).lend port.lend)
    (realRouted (LA := LA) external party raw rwords).lend own (controllerCodec E sid)
    stateWidth (codec_width E sid) p request s result h).le

end Preserve

/-! ## `lendCard` -/

/-- **Field `lendCard`** at the concrete ports: the routed real port lends no wires. -/
theorem controller_lendCard : HasLendCard 2 FourWay.routedReal
    (fun k q => Sum.elim (FourWay.partyPort.card k) (FourWay.rawReal.card k) q) := by
  have h : ∀ k q, Sum.elim (FourWay.partyPort.card k) (FourWay.rawReal.card k) q = 0 := by
    rintro k (q | q) <;> rfl
  exact (ComputableInPolyTime.const 0).of_enc_eq fun x => congrArg encUnary (h _ _)

/-! ## `elementary` -/

section Elementary
open CertifiedSimLower

/-- `publicRead` (load, evaluate, measure, unload) issues only lowerable requests: its two loads
are constant-XOR gates, the evaluation is an import. -/
theorem publicRead_lowerable (k : ℕ) (C : Finset (Fin 2)) (x : (shape k).Address) :
    QueriesSatisfy IsLowerable ((E k).publicRead sid C x) := by
  unfold Encoding.publicRead
  apply QueriesSatisfy.bind
  · exact .query (Or.inr ⟨_, rfl⟩)
  intro _
  apply QueriesSatisfy.bind
  · exact .query trivial
  intro _
  apply QueriesSatisfy.bind
  · exact .query trivial
  intro y
  apply QueriesSatisfy.bind
  · exact .query (Or.inr ⟨y, rfl⟩)
  exact fun _ => .pure _

/-- The simulator's physical handler issues only lowerable requests: ideal calls are imports. -/
theorem physical_lowerable (k : ℕ) (C : Finset (Fin 2)) (q : (shape k).Address ⊕ Sim.Net (shape k)) :
    QueriesSatisfy IsLowerable ((E k).physical sid C q) := by
  rcases q with x | p | q | w
  · exact publicRead_lowerable E sid k C x
  · exact .query trivial
  · exact .query trivial
  · exact .query trivial

/-- Every activation of `serve` issues only lowerable requests. -/
theorem serve_lowerable (k : ℕ) (C : Finset (Fin 2)) {M : Type} (init : ProbComp M)
    (step : (shape k).Schedule → M → Sim.Code (shape k) (Option (shape k).Message × M))
    (q : Sim.Control (shape k)) (m : M) :
    QueriesSatisfy IsLowerable ((((E k).serve sid C init step).handle q).run m) := by
  rcases q with j | q
  · exact .pure _
  · apply (OracleComp.queriesSatisfy_map_iff _ _).mpr
    exact satisfies_simulate (p := fun _ => True) (fun _ => trivial) ((E k).physical sid C)
      (fun q _ => physical_lowerable E sid k C q) (.of_forall (fun _ => trivial) _)

/-- Every activation of the unlowered controller issues only lowerable requests. -/
theorem controller_lowerable (k : ℕ) (C : Finset (Fin 2)) (q : Sim.Control (shape k))
    (s : (((E k).controller sid (enc k) (key k)).machine k C).State) :
    QueriesSatisfy IsLowerable
      (((((E k).controller sid (enc k) (key k)).machine k C).handle q).run s) := by
  have cases : ∀ C : Finset (Fin 2), C = ∅ ∨ C = {0} ∨ C = {1} ∨ C = Finset.univ := by decide
  rcases cases C with rfl | rfl | rfl | rfl
  · exact serve_lowerable E sid k ∅ _ Sim.honest q s
  · exact serve_lowerable E sid k {0} _ (Sim.single {0}) q s
  · exact serve_lowerable E sid k {1} _ (Sim.single {1}) q s
  · rcases q with j | q <;> exact .pure _

/-- Stamping access origins only renames imports. -/
theorem stamp_elementary {I V J Q α : Type} {P : Set (Caller I)} {R K : J → Type}
    {L B : Q → Type}
    {p : ProbOracleComp (QPorts V (Sum.elim K (Inside P L)) (R ⊕ₒ Inside P B)) α}
    (hp : QueriesSatisfy IsElementaryReq p) :
    QueriesSatisfy IsElementaryReq
      (ProbOracleComp.simulate (Quantum.GlobalPort.stamp (K := K) (L := L) (R := R) (B := B) P)
        p) := by
  apply satisfies_simulate (fun _ => trivial) _ _ hp
  rintro (⟨n, e, a⟩ | ⟨j | r, e⟩) hop
  · cases a <;> exact .query hop
  · exact .query trivial
  · exact .query trivial

/-- **Field `elementary`**: every activation of the routed elementary controller, from every
state, is elementary. Holds for every encoding `E`. -/
theorem controller_elementary : ∀ k C q s,
    QueriesSatisfy IsElementaryReq
      ((((Quantum.GlobalPort.routeAccess (controllerL E sid k)) k C).handle q).run s) :=
  fun k C q s => stamp_elementary
    (CertifiedSimLowerController.machine_elementary
      (((E k).controller sid (enc k) (key k)).machine k C)
      (controller_lowerable E sid k C) q s)

end Elementary

end QromOT.BatchOT.Grouped.Lattice.Certified
