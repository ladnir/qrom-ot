import QromOT.Grouped.Certified.Sender.CertificateAux.Growth
import QromOT.Grouped.Certified.Assembly.Caps

/-! # X4m2: the QPT certificate of the uniform sender machine

`senderCert hp W : DepQPTCertificate (senderFamily G sid w) closedWords (senderImports sid external)
emptyLend (senderLend external)` is the certificate `SlotCore.cert` asks for. It is built from X1n's
network program `hp : NetProgram Sid Op` and the word facts `W : SenderWords Sid`.

* `codec`: `familyCodec` (static words, the cache as cells, the memory word; `CertificateAux/Codec`).
* `handle`: by channel (`handle_ppt`): party (`party_ppt`), routed (`routed_ppt`), evaluation
  (`eval_ppt`, by `view_guarded_ppt`), programming (`program_ppt`).
* `normalize` (`norm_ppt`), `lendCard` (`lendCard_ppt`: party and routed lend nothing, the setup
  card of `SetupWords.hasLendCard`), `growth`/`preserve` (`CertificateAux/Growth`),
  `elementary` (`family_elementary`: compiled elementary gates), `init` (`boot_ppt`).

Also `family_bounded` (`IsDepReplyBounded`, by `imports_fit`) and the boot `boot_ppt`.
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
open QromOT.BatchOT.Global.CertifiedPrefix (closedWords emptyLend)
open Turing.MultiTapeTM ComputableInPolyTime
open Cslib.Encoding (encProd encBits encBool delimit undelimit dropDelimited length_delimit)
open FS.Seeded FS.Growing Direct Gate SenderMachine

variable {Sid : Type} [Global.Session Sid]

/-- **The boot followed by the state code is polynomial time**, from the word fact `W.boot`. -/
theorem boot_ppt (W : SenderWords Sid) {X : Type} {e : X ↪ List Bool} {k : X → ℕ}
    {a : X → List Bool} (hk : ComputableInPolyTime k e encUnary)
    (ha : ComputableInPolyTime a e encBits) :
    IsPPTOn e encBits (fun y => stateEnc Sid (k y) <$>
      (pure (bootFrom Sid (k y) (a y)) : ProbComp (SenderState Sid (k y)))) := by
  have h := (W.boot.comp (hk.prod ha)).isPPTOn
  simp only [map_pure]
  exact h

/-- The growth bound is polynomial. -/
theorem growth_poly : PolyBounded
    (fun pair : PPTParam 0 × List Bool => (encProd (encPPTParam 0) encBits pair).length)
    (fun pair => growth Sid pair.1 pair.2) := by
  refine ⟨fun n => 4 * (4 * (Global.Session.wire (Sid := Sid)).width + 3) * n, by fun_prop,
    fun pair => ?_⟩
  refine Nat.mul_le_mul_left _ ?_
  simp only [Cslib.Encoding.encProd_apply, List.length_append, length_delimit,
    Cslib.Encoding.encBits_apply, id]
  omega

variable [DecidableEq Sid] (G : GateCircuit Sid) (sid : Sid) (w : Polynomial ℕ)
  {AQ AR : ℕ → Type} {LA : (k : ℕ) → ℕ → AQ k → Type}
  (external : Presentation (fun k => LA k k) (fun k => netSpec (AQ k) (AR k)))

/-- **Every activation issues only elementary gates.** -/
theorem family_elementary (k : ℕ) (C : Finset (Fin 0)) (q) (s) :
    OracleComp.QueriesSatisfy IsElementaryReq (((senderFamily G sid w k C).handle q).run s) := by
  rcases q with (⟨i, x⟩ | (u | q)) | ⟨c, _ | ws⟩
  · exact .pure _
  · exact .pure _
  · exact .pure _
  · exact .bind (Plan.elementary _ _) fun _ => .pure _
  · exact .pure _

/-- **The machine's replies are polynomially bounded** (`imports_fit`). -/
theorem family_bounded :
    QMachine.IsDepReplyBounded (senderFamily G sid w) closedWords (senderImports sid external)
      emptyLend := by
  obtain ⟨b, hb⟩ := Wire.replyCap_poly.exists_polynomial_le
  have hs : ComputableInPolyTime (fun p : PPTParam 0 => p.secParam) (encPPTParam 0) encUnary := by
    fun_prop
  refine ⟨fun p => b.eval p.secParam, ((unary_eval b).comp hs).polyBounded,
    fun p q _ _ x _ => ?_⟩
  have h := imports_fit sid (LA := LA) external (cap := fun _ => 0) p.secParam q x.1
  exact h.trans (by simpa using (hb p.secParam).2)

omit [DecidableEq Sid] in
/-- **The lending card is polynomial time**: party and routed requests lend nothing. -/
theorem lendCard_ppt :
    HasLendCard 0 (senderImports sid external) (fun k =>
      Sum.elim (Sum.elim (partyPort.card k) ((realRouted (LA := LA) external partyPort rawReal
        routedReal).card k)) ((setupPort (Sid := Sid)).card k)) := by
  let X := PPTParam 0 × ((senderImports sid external).Channel × List Bool)
  let enc := encProd (encPPTParam 0) (encProd (encFinite (senderImports sid external).Channel)
    encBits)
  refine ComputableInPolyTime.finite_cases (input := enc) (tagEncoding := encFinite _)
    (tag := fun x : X => x.2.1)
    (branch := fun ch x => Sum.elim (Sum.elim (partyPort.card x.1.secParam)
      ((realRouted (LA := LA) external partyPort rawReal routedReal).card x.1.secParam))
      ((setupPort (Sid := Sid)).card x.1.secParam)
      ((senderImports sid external).decodeQuery x.1.secParam ch x.2.2)) (by unfold enc; fun_prop) ?_
  have hzero : ∀ k q, (realRouted (LA := LA) external partyPort rawReal routedReal).card k q = 0 := by
    rintro k (q | q) <;> rfl
  rintro ((_ | _) | ch)
  · exact (ComputableInPolyTime.const 0).of_enc_eq fun _ => rfl
  · exact (ComputableInPolyTime.const 0).of_enc_eq fun _ => congrArg encUnary (hzero _ _)
  · exact (SetupWords.hasLendCard (n := 0) setupEntry setupEntry_valid _ _ encoding_gate_ppt).comp
      (g := fun x : X => (x.1, ch, x.2.2)) (by unfold enc; fun_prop)

variable {Op : Type} [DecidableEq Op] [Finite Op] (hp : NetProgram Sid Op) (W : SenderWords Sid)
include hp W

/-- **One lowered activation is polynomial time**, by channel. -/
theorem handle_ppt :
    IsOraclePPTOn
      (encHandlerCall (encPPTParam 0) (encFinite (senderImports sid external).Channel) encBits)
      (encProd encBits encBits)
      (fun x => step G sid w external x.1 x.2.1 x.2.2) := by
  let X := PPTParam 0 × ((senderImports sid external).Channel × List Bool) × List Bool
  let enc := encHandlerCall (encPPTParam 0) (encFinite (senderImports sid external).Channel) encBits
  have hk : ComputableInPolyTime (fun x : X => x.1.secParam) enc encUnary := by
    unfold enc encHandlerCall; fun_prop
  have hr : ComputableInPolyTime (fun x : X => x.2.1.2) enc encBits := by
    unfold enc encHandlerCall; fun_prop
  have hs : ComputableInPolyTime (fun x : X => x.2.2) enc encBits := by
    unfold enc encHandlerCall; fun_prop
  refine IsOraclePPTOn.finite_cases (input := enc) (tagEncoding := encFinite _)
    (tag := fun x : X => x.2.1.1)
    (branch := fun ch x => step G sid w external x.1 (ch, x.2.1.2) x.2.2)
    (by unfold enc encHandlerCall; fun_prop) ?_
  rintro ((_ | _) | (_ | _))
  · exact party_ppt G sid w external hk hr hs W
  · exact routed_ppt G sid w external hk hr hs W hp
  · exact eval_ppt G sid w external hk hs W
  · exact program_ppt G sid w external hk hr hs W

/-- **X4m2: the QPT certificate of the sender family against the caller's imports.** -/
def senderCert :
    DepQPTCertificate (senderFamily G sid w) closedWords (senderImports sid external) emptyLend
      (senderLend external) where
  codec := familyCodec G sid w
  own := fun _ => Fin.valEmbedding
  init := boot_ppt W (k := fun p : PPTParam 0 => p.secParam) (a := fun _ => []) (by fun_prop)
    (by fun_prop)
  handle := handle_ppt G sid w external hp W
  normalize := norm_ppt (k := fun x : PPTParam 0 × List Bool => x.1.secParam) (by fun_prop) W
    (snd _ _)
  lendCard := lendCard_ppt sid external
  growth := growth Sid
  growth_poly := growth_poly
  preserve := step_preserve G sid w external
  elementary := family_elementary G sid w

end QromOT.BatchOT.Grouped.Lattice.Certified.SenderCert
