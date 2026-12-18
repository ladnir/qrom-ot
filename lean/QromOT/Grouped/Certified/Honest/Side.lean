import QromOT.Grouped.Certified.Lowered
import QromOT.Grouped.Certified.Honest.State
import QromOT.Grouped.Certified.Instance.Party
import QromOT.Grouped.Certified.Instance.RealNet
import QromOT.Efficiency.Honest.Size
import QromOT.Efficiency.Execution.PartyUniformCodec
import QromOT.Efficiency.Simulator.Link.LowerController

/-! # X2e: the side fields of the honest certificate

The fields of `honest_certificateL` (`Honest/Main.lean`) that do not depend on the compiled
handler, for the machine family
`fun k C => Quantum.GlobalPort.bindTarget ((realL E sid port external party).protocol k) k C`:

* `honestCodec` (field `codec`): the transparent word codec of `memoryCodeX2`
  (`HonestQPTState.wordCodec (memoryCodeX2.code k) (memoryCodeX2.dflt k)`, the same for every
  corruption set); its words have the fixed width `(memoryCodeX2.code k).width`
  (`honestCodec_length`);
* `honest_normalize` (field `normalize`): from `CertifiedPartyUniform.normalize_ppt`;
* `honest_lendCard` (field `lendCard`): neither the party port nor the raw real network lends;
* `honestGrowth`, `honestGrowth_poly`, `honest_preserve` (fields `growth`, `growth_poly`,
  `preserve`): growth `0`, from the fixed width (`HonestQPTSize.preserve_fixed`);
* `honest_elementary` (field `elementary`): every activation of `realL` is elementary. The
  unlowered activation only issues lowerable requests (`real_lowerable`: party activations are
  pure, network activations substitute the four-query read `E.read`, `read_lowerable`), so the
  lowered machine is elementary (`CertifiedSimLowerController.machine_elementary`), and installing
  the reserved component (`component_elementary`) preserves this.

`honest_elementary` holds for every encoding `E`: it depends neither on D0 nor on the compiler.
-/
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1600000
set_option synthInstance.maxSize 4096
namespace QromOT.BatchOT.Grouped.Lattice.Certified
open Cslib Cslib.Quantum Cslib.Crypto Cslib.Crypto.Protocols.UC Cslib.Crypto.Protocols.UC.Quantum
open Cslib.Crypto.Protocols.UC.Quantum.Computational
open Cslib.Crypto.Protocols.UC.GlobalPort (Stamped Inside)
open Cslib.Crypto.Protocols.UC.ProgrammableRO (Position)
open Cslib.Crypto.Protocols.UC.Quantum.ProgrammableRO (Request held)
open QromOT.BatchOTq QromOT.BatchOT.Grouped.Shape QromOT.BatchOT.Grouped.Shape.Encoding
open FS.Growing FS.Growing.Regev
open QromOT.BatchOT.Global
open OracleComp (QueriesSatisfy)
open scoped Classical NNReal
open Turing.MultiTapeTM

variable {Sid : Type} [Fintype Sid] [DecidableEq Sid]
  (E : ∀ k, (shape k).Encoding Sid) (sid : Sid)
variable (port : SetupPort E)
variable {AQ AR : ℕ → Type} {LA : (k : ℕ) → ℕ → AQ k → Type}
  (external : Presentation (fun k => LA k k) (fun k => netSpec (AQ k) (AR k)))
variable (party : PartyPort)

/-! ## Codec -/

/-- **The state codec** of the honest certificate: the transparent word codec of
`memoryCodeX2` (independent of the corruption set). -/
def honestCodec : DepQStateCodec (fun k C => Quantum.GlobalPort.bindTarget
    ((realL E sid port (LA := LA) external party).protocol k) k C) :=
  fun k _ => HonestQPTState.wordCodec (memoryCodeX2.code k) (memoryCodeX2.dflt k)

omit [Fintype Sid] [DecidableEq Sid] in
theorem honestCodec_enc (k : ℕ) (C : Finset (Fin 2)) (m : (shape k).Memory) :
    (honestCodec E sid port (LA := LA) external party k C).enc m =
      CertifiedNetworkPorts.word (memoryCodeX2.code k) m := rfl

omit [Fintype Sid] [DecidableEq Sid] in
theorem honestCodec_decode (k : ℕ) (C : Finset (Fin 2)) (w : List Bool) :
    (honestCodec E sid port (LA := LA) external party k C).decode w =
      CertifiedNetworkPorts.readWord (memoryCodeX2.code k) (memoryCodeX2.dflt k) w := rfl

omit [Fintype Sid] [DecidableEq Sid] in
/-- Every state word has the fixed width of the memory code. -/
theorem honestCodec_length (k : ℕ) (C : Finset (Fin 2)) (m : (shape k).Memory) :
    ((honestCodec E sid port (LA := LA) external party k C).enc m).length =
      (memoryCodeX2.code k).width :=
  memory_fixed k m

/-! ## `normalize` -/

omit [Fintype Sid] [DecidableEq Sid] in
/-- **Field `normalize`.** -/
theorem honest_normalize : ComputableInPolyTime
    (fun x : PPTParam 2 × List Bool =>
      (honestCodec E sid port (LA := LA) external party x.1.secParam x.1.corrupted).enc
        ((honestCodec E sid port (LA := LA) external party x.1.secParam x.1.corrupted).decode
          x.2))
    (encProd (encPPTParam 2) encBits) encBits := by
  have hk : ComputableInPolyTime (fun p : PPTParam 2 => p.secParam) (encPPTParam 2) encUnary := by
    fun_prop
  have hp : ComputableInPolyTime (fun x : PPTParam 2 × List Bool => (x.1.secParam, x.2))
      (encProd (encPPTParam 2) encBits) CertifiedPartyUniform.encSizedWord :=
    (hk.comp (ComputableInPolyTime.fst _ _)).prod (ComputableInPolyTime.snd _ _)
  refine ((CertifiedPartyUniform.normalize_ppt memoryCodeX2.code memoryCodeX2.dflt
    memoryCodeX2.valid memoryCodeX2.dflt_ppt).comp hp).of_enc_eq fun x => ?_
  rw [honestCodec_enc, honestCodec_decode]
  rfl

/-! ## `growth` and `preserve` -/

/-- **Field `growth`**: the encoded state never grows. -/
def honestGrowth : PPTParam 2 → List Bool → ℕ := fun _ _ => 0

/-- **Field `growth_poly`.** -/
theorem honestGrowth_poly : PolyBounded
    (fun pair : PPTParam 2 × List Bool => (encProd (encPPTParam 2) encBits pair).length)
    (fun pair => honestGrowth pair.1 pair.2) :=
  PolyBounded.const 0

variable (raw : RawPort realNetwork)

omit [Fintype Sid] [DecidableEq Sid] in
/-- **Field `preserve`** with growth `honestGrowth` (fixed width), for the ports of
`HonestCertL` and every wire-position field `own`. -/
theorem honest_preserve (own : ∀ k, WirePos ((E k).Scratch)) (p : PPTParam 2)
    (request : (party.words.sum raw.words).Channel × List Bool)
    (s : (Quantum.GlobalPort.bindTarget
      ((realL E sid port (LA := LA) external party).protocol p.secParam) p.secParam
        p.corrupted).State) :
    ∀ result ∈ OracleComp.support
      (qWordHandleDep (fun k C => Quantum.GlobalPort.bindTarget
          ((realL E sid port (LA := LA) external party).protocol k) k C)
        port.words (party.words.sum raw.words) port.lend
        (DepWordInterface.lendSum party.lend raw.lend) own
        (honestCodec E sid port (LA := LA) external party) p request
        ((honestCodec E sid port (LA := LA) external party p.secParam p.corrupted).enc s)),
      result.2.length ≤
        ((honestCodec E sid port (LA := LA) external party p.secParam p.corrupted).enc s).length +
          honestGrowth p request.2 := by
  intro result h
  exact Nat.le_add_right_of_le (HonestQPTSize.preserve_fixed port.words (party.words.sum raw.words) port.lend
    (DepWordInterface.lendSum party.lend raw.lend) own
    (honestCodec E sid port (LA := LA) external party)
    (fun k _ => (memoryCodeX2.code k).width)
    (fun k C m => honestCodec_length E sid port external party k C m) p request s result h).le

/-! ## `elementary` -/

section Elementary
open CertifiedSimLower

omit [Fintype Sid] [DecidableEq Sid] in
/-- The four-query read `E.read` (load, evaluate, measure, unload) issues only lowerable
requests: its two register loads are constant-XOR gates, the evaluation is an import. -/
theorem read_lowerable (k : ℕ) (i : Fin 2) (x : (shape k).Address) :
    QueriesSatisfy IsLowerable ((E k).read sid i x) := by
  unfold Encoding.read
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

omit [Fintype Sid] [DecidableEq Sid] in
/-- Every activation of the unlowered real machine issues only lowerable requests: party
activations are pure, network activations substitute `E.read` into `network`. -/
theorem real_lowerable (k : ℕ) (C : Finset (Fin 2))
    (q : (Fin 2 × BatchInput (batch k)) ⊕ (shape k).Schedule) (st : (shape k).Memory) :
    QueriesSatisfy IsLowerable ((((E k).real sid (enc k) (key k) k C).handle q).run st) := by
  rcases q with ⟨i, x⟩ | q
  · exact .pure _
  · exact satisfies_simulate (p := fun _ => True) (fun _ => trivial) ((E k).read sid (active q))
      (fun x _ => read_lowerable E sid k _ x) (.of_forall (fun _ => trivial) _)

/-- Installing the reserved component (`GlobalPort.component`) preserves elementary requests:
it only renames imports. -/
theorem component_elementary {I Q V α : Type} {B L : Q → Type} {D : Set I}
    {p : ProbOracleComp (QPorts V (Inside D L) (Inside D B)) α}
    (hp : QueriesSatisfy IsElementaryReq p) :
    QueriesSatisfy IsElementaryReq
      (ProbOracleComp.simulate (Quantum.GlobalPort.component (B := B) (L := L) D) p) := by
  apply satisfies_simulate (fun _ => trivial) _ _ hp
  rintro (⟨n, e, a⟩ | ⟨r, e⟩) hop
  · cases a <;> exact .query hop
  · exact .query trivial

omit [Fintype Sid] [DecidableEq Sid] in
/-- **Field `elementary`**: every activation of the elementary real family, from every state, is
elementary. Holds for every encoding `E`. -/
theorem honest_elementary : ∀ k C q s,
    QueriesSatisfy IsElementaryReq
      (((Quantum.GlobalPort.bindTarget
        ((realL E sid port (LA := LA) external party).protocol k) k C).handle q).run s) :=
  fun k C q s => component_elementary
    (CertifiedSimLowerController.machine_elementary ((E k).real sid (enc k) (key k) k C)
      (real_lowerable E sid k C) q s)

end Elementary

/-! ## `lendCard` -/

/-- **Field `lendCard`**: neither the party port nor the raw real network lends wires. -/
theorem honest_lendCard : HasLendCard 2 (FourWay.partyPort.words.sum FourWay.rawReal.words)
    (fun k q => Sum.elim (FourWay.partyPort.card k) (FourWay.rawReal.card k) q) := by
  have h : ∀ k q, Sum.elim (FourWay.partyPort.card k) (FourWay.rawReal.card k) q = 0 := by
    rintro k (q | q) <;> rfl
  exact (ComputableInPolyTime.const 0).of_enc_eq fun x => congrArg encUnary (h _ _)

end QromOT.BatchOT.Grouped.Lattice.Certified
