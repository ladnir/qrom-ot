import QromOT.Grouped.Certified.Controller.Codec
import QromOT.Grouped.Certified.Controller.MailAux.Word
import QromOT.Grouped.Certified.Instance.RealNet

/-! # X3m: the full-corruption branch of the controller certificate

At `C = univ` the controller (`Shape.Encoding.controller`) is the pure mailbox: its state is
`Encoding.Mail` (definitionally the machine state), party requests reply `none`, network
requests run `Encoding.route`. Lowering and access routing leave the pure activation unchanged
(`native_full`, by `rfl`).

* `mailStep`: the typed activation; `native_full`: the actual activation is `pure (mailStep …)`;
* `codec_univ_enc`, `codec_univ_decode`: `controllerCodec` at `univ` is `wordCodec mailCode`;
* `full_init`, `full_init_ppt`: the `univ` branch of field `init` (`pure (none, none)`), in the
  form `IsPPTOn (encPPTParam 2) encBits (fun p => (controllerCodec E sid p.secParam univ).enc <$>
  (routeAccess (controllerL E sid p.secParam) p.secParam univ).init)` for X3i's `finite_cases`;
* `full_step_word`: the certificate's word activation at `univ` is `pure (mailWord k w s)`
  (`MailAux/Word.lean`);
* **`full_branch_ppt`**: `ControllerBranchPPT … own Finset.univ` (the `full` argument of
  `controller_handle_from_cases`) at the real routed port `FourWay.routedReal`, for every setup
  port, control presentation, party port, raw real port, ideal ports and wire positions `own`.
-/
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1600000
set_option synthInstance.maxSize 4096

namespace QromOT.BatchOT.Grouped.Lattice.Certified
open Cslib Cslib.Quantum Cslib.Crypto Cslib.Crypto.Protocols.UC Cslib.Crypto.Protocols.UC.Quantum
open Cslib.Crypto.Protocols.UC.Quantum.Computational Cslib.Probability
open Turing.MultiTapeTM
open QromOT.BatchOTq QromOT.BatchOT.Grouped.Shape QromOT.BatchOT.Grouped.Shape.Encoding
open FS.Growing FS.Growing.Regev
open QromOT.BatchOT.Global.CertifiedNetworkPorts (word readWord)
open FourWay.SimState (mailCode)
open ControllerMail

variable {Sid : Type} (E : ∀ k, (shape k).Encoding Sid) (sid : Sid)

/-! ## The typed activation -/

/-- The full-corruption activation of `Shape.Encoding.controller`. -/
def mailStep {k : ℕ} :
    RoutedNetQ 2 (BatchInput (batch k)) (shape k).Schedule → Encoding.Mail (shape k) →
      RoutedNetR (OTOutput (batch k).Output) (Option (shape k).Message) × Encoding.Mail (shape k)
  | .inl _, m => (.inl none, m)
  | .inr q, m => Prod.map Sum.inr id (route q m)

/-- The elementary routed activation at `univ` is the pure mailbox. -/
theorem native_full (k : ℕ) (q : RoutedNetQ 2 (BatchInput (batch k)) (shape k).Schedule)
    (s : Encoding.Mail (shape k)) :
    (((Quantum.GlobalPort.routeAccess (controllerL E sid k)) k Finset.univ).handle q).run s =
      pure (mailStep q s) := by
  rcases q with q | q <;> rfl

/-! ## The codec at `univ` -/

private theorem word_transfer {X Y : Type} (c : BitCode X) (e : Y ≃ X) (y : Y) :
    word (c.transfer e) y = word c (e y) := rfl

private theorem readWord_transfer {X Y : Type} (c : BitCode X) (e : Y ≃ X) (f : Y)
    (w : List Bool) : readWord (c.transfer e) f w = e.symm (readWord c (e f) w) := by
  unfold readWord
  change (if h : w.length = c.width then _ else f) = _
  split
  · change ((c.dec _).map e.symm).getD f = _
    conv_lhs => rw [← e.symm_apply_apply f]
    rw [Option.getD_map]
    rfl
  · simp

theorem codec_univ_enc (k : ℕ) (st : Encoding.Mail (shape k)) :
    (controllerCodec E sid k Finset.univ).enc st = word (mailCode k) st := by
  change word (codeAt E sid k Finset.univ) st = _
  simp only [codeAt, word_transfer, stateCodeAt, dite_true]
  rfl

theorem codec_univ_decode (k : ℕ) (w : List Bool) :
    (controllerCodec E sid k Finset.univ).decode w = readWord (mailCode k) (none, none) w := by
  change readWord (codeAt E sid k Finset.univ) (controllerDefault E sid k Finset.univ) w = _
  simp only [codeAt, readWord_transfer, stateCodeAt, dite_true]
  rfl

/-! ## Initialization at `univ` -/

/-- The full-corruption controller starts with empty mailboxes. -/
theorem full_init (k : ℕ) :
    (controllerCodec E sid k Finset.univ).enc <$>
        ((Quantum.GlobalPort.routeAccess (controllerL E sid k)) k Finset.univ).init =
      pure (word (mailCode k) (none, none)) := by
  change (controllerCodec E sid k Finset.univ).enc <$>
    (pure (none, none) : ProbComp (Encoding.Mail (shape k))) = _
  rw [map_pure, codec_univ_enc]

/-- **The `univ` branch of field `init`** (for X3i's `finite_cases` on the corruption set). -/
theorem full_init_ppt : IsPPTOn (encPPTParam 2) encBits (fun p : PPTParam 2 =>
    (controllerCodec E sid p.secParam Finset.univ).enc <$>
      ((Quantum.GlobalPort.routeAccess (controllerL E sid p.secParam)) p.secParam
        Finset.univ).init) := by
  have hk : ComputableInPolyTime (fun p : PPTParam 2 => p.secParam) (encPPTParam 2) encUnary := by
    fun_prop
  have h := FourWay.SimState.mailDefault.ppt.comp hk
  simp only [Function.comp_def] at h
  exact h.isPPTOn.congr fun p => congrArg ProbComp.eval (full_init E sid p.secParam).symm

/-! ## The branch -/

section Branch

variable (port : SetupPort E)
  {AQ AR : ℕ → Type} {LA : (k : ℕ) → ℕ → AQ k → Type}
  (external : Presentation (fun k => LA k k) (fun k => netSpec (AQ k) (AR k)))
  (party : PartyPort) (raw : RawPort realNetwork) (iraw : RawPort idealNetwork)
  (iwords : DepWordInterface (fun k => netSpec
    (RoutedNetQ 2 (BatchInput (batch k)) (Sim.Back (shape k)))
    (RoutedNetR (OTOutput (batch k).Output) Sim.Reply)))
  (own : ∀ k, WirePos ((E k).Scratch))

/-- The word activation at `univ`, typed. -/
theorem full_step_typed (p : PPTParam 2) (req : Unit × List Bool) (s : List Bool) :
    ControllerStep E sid port external party raw iraw FourWay.routedReal iwords own
        { p with corrupted := Finset.univ } req s =
      let q := FourWay.routedReal.decodeQuery p.secParam req.1 req.2
      let r := mailStep q (readWord (mailCode p.secParam) (none, none) s)
      pure (FourWay.routedReal.reply p.secParam q r.1, word (mailCode p.secParam) r.2) := by
  obtain ⟨k, cap, C⟩ := p
  unfold ControllerStep qWordHandleDep qWordHandle
  dsimp only [DepWordInterface.atParam]
  erw [native_full, qLowerWith_pure, map_pure]
  rw [codec_univ_decode, codec_univ_enc]

/-- The routed real request: the first bit selects the network (`true`) or the party port. -/
theorem routedReal_decode (k : ℕ) (w : List Bool) :
    FourWay.routedReal.decodeQuery k () w =
      if w.headD false then Sum.inr (readWord (FourWay.Wire.schedule k) (.read 0) w.tail)
      else Sum.inl (readWord (QromOT.BatchOT.Global.CertifiedNetworkCodecs.partyRequest (batch k)
        (FourWay.Wire.fields k)) (0, .query) w.tail) := rfl

/-- **The word activation at `univ`** is the deterministic word program `mailWord`. -/
theorem full_step_word (p : PPTParam 2) (req : Unit × List Bool) (s : List Bool) :
    ControllerStep E sid port external party raw iraw FourWay.routedReal iwords own
        { p with corrupted := Finset.univ } req s =
      pure (mailWord p.secParam req.2 s) := by
  rw [full_step_typed]
  dsimp only
  congr 1
  obtain ⟨u, w⟩ := req
  cases u
  generalize hm : readWord (mailCode p.secParam) (none, none) s = m
  have hstate : stateWord p.secParam s = word (mailCode p.secParam) m := by rw [stateWord, hm]
  rw [routedReal_decode, mailWord, hstate]
  dsimp only
  cases h : w.headD false
  · simp only [Bool.false_eq_true, ite_false, mailStep, partyNone_exact]
    rfl
  · simp only [ite_true, mailStep, scheduleWord, List.drop_one, netStep_exact]
    rfl

/-- **The full-corruption branch** of the controller certificate (argument `full` of
`controller_handle_from_cases`), at the routed real port `FourWay.routedReal`. -/
theorem full_branch_ppt :
    ControllerBranchPPT E sid port external party raw iraw FourWay.routedReal iwords own
      Finset.univ := by
  let X := PPTParam 2 × (Unit × List Bool) × List Bool
  let enc := encHandlerCall (encPPTParam 2) (encFinite Unit) encBits
  have hk : ComputableInPolyTime (fun x : X => x.1.secParam) enc encUnary := by
    unfold X enc encHandlerCall
    fun_prop
  have hw : ComputableInPolyTime (fun x : X => x.2.1.2) enc encBits := by
    unfold X enc encHandlerCall
    fun_prop
  have hs : ComputableInPolyTime (fun x : X => x.2.2) enc encBits := by
    unfold X enc encHandlerCall
    fun_prop
  exact ((ControllerMail.mailWord_ppt hk hw hs).isOraclePPTOn
    (Operation := DeviceOperation ⊕
      ((idealRouted (LA := LA) external party iraw iwords).words.sum port.words).Channel)).of_eq
    fun x => (full_step_word E sid port external party raw iraw iwords own x.1 x.2.1 x.2.2).symm

end Branch

end QromOT.BatchOT.Grouped.Lattice.Certified
