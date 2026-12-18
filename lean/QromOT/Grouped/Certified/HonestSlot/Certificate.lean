import QromOT.Grouped.Certified.HonestSlot.CertificateAux.Network
import QromOT.Grouped.Certified.HonestSlot.CertificateAux.Growth

/-! # X5m2: the certificate of the uniform honest-slot machine

Every field of `HonestMachineAt` other than `run`, for X5m1's `honestMachine G sid w fake`
against the caller's imports at the concrete instance, from

* the two programs `P : LazyPrograms Sid (DeviceOperation ⊕ Empty)` (X1p2b, X1p4; closed instance
  `HonestSlotMachine.lazyPrograms` in `FinalAux/Programs.lean`), and
* **`HonestWords Sid fake`** (explicit hypotheses; `step` is proved by X5w, `honest_step_words`):
  - `boot`: the boot state word `stateEnc Sid k (bootState Sid k w)` is uniform polynomial time
    (no modulus is computed: the boot copies the modulus words of the side word and normalizes
    the banks, audit 4, fix (b)),
  - `step : StepWords Sid fake`: the live step (clock and lazy cache) on words.

The table words (`tableWords`: X4o's entry pairs) and the static normalization
(`static_norm_ppt`) are proved.

Results:

* `handle_ppt`: the lowered activation, by its finite channel (`finite_cases`): party
  (`party_ppt`), routed (`control_ppt` / `net_ppt` on the tag bit), evaluation (`eval_ppt`),
  programming (`program_ppt`).
* `honestCert`: the `DepQPTCertificate` (codec `familyCodec`, normalization `norm_ppt`, lend card of
  the imports, growth `growthOf`, `preserve_step`, elementary activations).
* `honest_bounded`: `IsDepReplyBounded` (X4g's `imports_fit`, cap `Wire.replyCap`).
* `honest_hboot`: the boot `honestBoot` is PPT.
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
open QromOT.BatchOT.Global.CertifiedPrefix (closedWords emptyLend)
open Turing.MultiTapeTM ComputableInPolyTime
open Cslib.Encoding (encProd encBits encBool)
open FS.Seeded FS.Growing Direct Gate HonestSlotMachine

variable (Sid : Type) [Global.Session Sid] in
/-- **The boot word fact**: the boot state word `stateEnc Sid k (bootState Sid k w)` is uniform
polynomial time in `(k, w)`. -/
abbrev HonestBootWords : Prop :=
  ComputableInPolyTime (fun x : ℕ × List Bool => stateEnc Sid x.1 (bootState Sid x.1 x.2))
    (encProd encUnary encBits) encBits

variable (Sid : Type) [Global.Session Sid] in
/-- **The word-level hypotheses of the certificate** (see the module docstring; `step` is X5w's
`honest_step_words`). -/
structure HonestWords (fake : Bool) : Prop where
  /-- The boot state word is uniform polynomial time. -/
  boot : HonestBootWords Sid
  /-- The live step on words. -/
  step : StepWords Sid fake

variable {Sid : Type} [Global.Session Sid] [DecidableEq Sid]
variable (G : GateCircuit Sid) (sid : Sid) (w : Polynomial ℕ) (fake : Bool)
  {AQ AR : ℕ → Type} {LA : (k : ℕ) → ℕ → AQ k → Type}
  (external : Presentation (fun k => LA k k) (fun k => netSpec (AQ k) (AR k)))
  (H : HonestWords Sid fake) (P : LazyPrograms Sid (DeviceOperation ⊕ Empty))

/-! ### The activation -/

include H P in
/-- **The lowered word activation is uniform strict oracle PPT.** -/
theorem handle_ppt :
    IsOraclePPTOn (Operation := DeviceOperation ⊕ Empty)
      (encHandlerCall (encPPTParam 0) (encFinite (honestImports sid external).Channel) encBits)
      (encProd encBits encBits) (fun x => step G sid w fake external x.1 x.2.1 x.2.2) := by
  let Ch := (honestImports sid (LA := LA) external).Channel
  have hsec : ComputableInPolyTime (fun q : PPTParam 0 => q.secParam) (encPPTParam 0) encUnary := by
    fun_prop
  have hk := hsec.comp' (fst (encPPTParam 0) (encProd (encProd (encFinite Ch) encBits) encBits))
  have hreq := (fst (encProd (encFinite Ch) encBits) encBits).comp'
    (snd (encPPTParam 0) (encProd (encProd (encFinite Ch) encBits) encBits))
  have hr := (snd (encFinite Ch) encBits).comp' hreq
  have htag := (fst (encFinite Ch) encBits).comp' hreq
  have hs := (snd (encProd (encFinite Ch) encBits) encBits).comp'
    (snd (encPPTParam 0) (encProd (encProd (encFinite Ch) encBits) encBits))
  refine (IsOraclePPTOn.finite_cases (tag := fun x => x.2.1.1)
    (branch := fun ch x => step G sid w fake external x.1 (ch, x.2.1.2) x.2.2) htag ?_).of_eq
    fun x => rfl
  rintro ((⟨⟩ | ⟨⟩) | (_ | _))
  · exact party_ppt G sid w fake external hk hr hs (tableWords Sid) H.step
  · have hcond := bitsHeadDWithInput hr (const false)
    have hr' := bitsDropWithInput hr (const 1)
    have hyes := net_ppt G sid w fake external hk hr' hs (tableWords Sid) H.step P
    have hno := control_ppt G sid w fake external (r := fun x => x.2.1.2.drop 1) hk hs (tableWords Sid)
    refine (hyes.cond hcond hno).of_eq fun x => ?_
    rcases x with ⟨q, ⟨ch, r⟩, s⟩
    rcases r with _ | ⟨_ | _, t⟩
    · exact (step_routed_control G sid w fake external q (false :: ([] : List Bool).drop 1) s
        rfl).trans (step_routed_control G sid w fake external q [] s rfl).symm
    · rfl
    · rfl
  · exact eval_ppt G sid w fake external hk hs (tableWords Sid)
  · exact program_ppt G sid w fake external hk hr hs (tableWords Sid)

/-! ### The certificate -/

/-- The lend card of the imports. -/
theorem imports_card :
    HasLendCard 0 (honestImports sid (LA := LA) external)
      (fun k => Sum.elim (Sum.elim (partyPort.card k)
        ((realRouted (LA := LA) external partyPort rawReal routedReal).card k))
        ((setupPort (Sid := Sid)).card k)) := by
  have hP : HasLendCard 0 partyPort.words partyPort.card := ComputableInPolyTime.const 0
  have hR : HasLendCard 0 routedReal
      ((realRouted (LA := LA) external partyPort rawReal routedReal).card) := by
    refine (ComputableInPolyTime.const (encOut := encUnary) 0).of_enc_eq fun x => ?_
    rcases routedReal.decodeQuery x.1.secParam x.2.1 x.2.2 with q | q <;> rfl
  have hG : HasLendCard 0 (setupPort (Sid := Sid)).words (setupPort (Sid := Sid)).card :=
    SetupWords.hasLendCard setupEntry setupEntry_valid _ _ encoding_gate_ppt
  exact (hP.sum hR).sum hG

include H P in
/-- **The certificate of the honest machine.** -/
def honestCert :
    DepQPTCertificate (fun k C => honestMachine G sid w fake k C) closedWords
      (honestImports sid external) emptyLend (honestLend external) where
  codec := familyCodec G sid w fake
  own _ := Fin.valEmbedding
  init := by
    have hsec : ComputableInPolyTime (fun q : PPTParam 0 => q.secParam) (encPPTParam 0)
        encUnary := by fun_prop
    exact (H.boot.comp' (g := fun q : PPTParam 0 => (q.secParam, ([] : List Bool)))
      (hsec.prod (const []))).isPPTOn
  handle := handle_ppt G sid w fake external H P
  normalize := norm_ppt (k := fun x : PPTParam 0 × List Bool => x.1.secParam)
    (by fun_prop) (snd _ _) (tableWords Sid)
  lendCard := imports_card sid external
  growth _ r := growthOf Sid r
  growth_poly := growthOf_poly
  preserve p req s res hres := preserve_step G sid w fake external p req s res hres
  elementary k C q s := by
    rcases q with i | ⟨c, _ | ws⟩
    · exact .pure _
    · exact OracleComp.QueriesSatisfy.bind (Plan.elementary _ _) fun _ => .pure _
    · exact .pure _

/-- **The replies are polynomially bounded** (cap `Wire.replyCap`). -/
theorem honest_bounded :
    QMachine.IsDepReplyBounded (fun k C => honestMachine G sid w fake k C) closedWords
      (honestImports sid (LA := LA) external) emptyLend := by
  have hsec : ComputableInPolyTime (fun q : PPTParam 0 => q.secParam) (encPPTParam 0) encUnary := by
    fun_prop
  exact ⟨fun p => Wire.replyCap p.secParam, (Wire.replyCap_ppt.comp hsec).polyBounded,
    fun p q _ _ x _ => imports_fit (cap := fun _ => 0) sid external p.secParam q x.1⟩

/-- **The boot is PPT** in the parameter and the input word. -/
theorem honest_hboot :
    IsPPTOn encEnvParam encBits (fun e =>
      ((honestCert G sid w fake external H P).codec e.secParam ∅).enc <$>
        honestBoot Sid e.secParam e.aux) := by
  have he : ComputableInPolyTime (fun e : EnvParam => (e.secParam, e.aux)) encEnvParam
      (encProd encUnary encBits) := by realize_ppt
  exact (H.boot.comp' (g := fun e : EnvParam => (e.secParam, e.aux)) he).isPPTOn

end QromOT.BatchOT.Grouped.Lattice.Certified.HonestCert
