import QromOT.Grouped.Certified.Compile.Programs.InspectAux.Labels
import QromOT.Grouped.Certified.Compile.Programs.SimReadsAux.Unmask
import QromOT.Grouped.Certified.Compile.Programs.NetworkAux.Words
import QromOT.Grouped.Certified.Compile.Programs.InspectAux.Writes

/-! # X1s2: `inspect` compiled

`Reads.inspect K r d R` (`Grouped/Inspect.lean`) runs the honest check `Reads.check` at the
receiver tape `branch K r r.choice`; on `none` it returns `none`, on `some x` it reads all the
labels (`Reads.allLabels`) and returns `some (x ∘ S.coord, extract c r.choice S.cands)`.

* `Compiled.check` (X1p3) at the switched tape (`InspectAux.branchRcvW`, the choices are the
  prefix `n k * 2` bits of the receiver tape: `choice_take`);
* the continuation (`inspectK`) is compiled over the index extended by the raw check word: a
  `Compiled.ite` on its head bit between `pure none` (`option_none_word`) and
  `Compiled.allLabels` followed by the word map `someW` (the labels from the check word, then
  the extracted difference `extractW`; `someW_exact`).

The output code is `option (SimState.deliverCode k)`, the `deliver` payload of the simulator
stage (`SenderPrograms.inspect`).
-/
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxRecDepth 8192
set_option maxHeartbeats 1600000
set_option synthInstance.maxSize 4096

namespace QromOT.BatchOT.Grouped.Lattice.Certified
open Cslib Cslib.Quantum Cslib.Crypto Cslib.Probability
open Cslib.Crypto.Protocols.UC Cslib.Crypto.Protocols.UC.Quantum
open Turing.MultiTapeTM ComputableInPolyTime
open QromOT.BatchOTq QromOT.BatchOT.Grouped.Shape QromOT.BatchOT.Grouped.Shape.Encoding
open QromOT.BatchOT.Global.CertifiedNetworkPorts (word)
open QromOT.BatchOT.Global.CertifiedNetworkCodecs (option)
open QromOT.BatchOT.Global.CertifiedPartyUniform (length_word word_prod width_pi option_none_word
  width_prod)
open FS.Growing FourWay
open FourWay.LinearWord (labelsCode)
open InspectAux (cubeCode branchRcvW branchRcvW_ppt branchRcvW_exact extractW extractW_ppt
  extractW_exact)
open CheckAux (ext ext_orders fullDec normWord normWord_ppt word_fullDec fullDec_word
  receiver_word rcvChoice_length)
open NetworkAux (opt_some opt_head)

namespace InspectAux

theorem choice_take (k : ℕ) (r : (shape k).Receiver) :
    (word (State.receiver k) r).take (n k * 2) = word (State.rcvChoice k) r.choice := by
  rw [receiver_word]
  exact List.take_left' (rcvChoice_length k _)

/-- The continuation of `inspect` after the check. -/
def inspectK {k : ℕ} (K : (shape k).G → (shape k).A → (batch k).KeyCoins) (r : (shape k).Receiver)
    (d : BitVec (batch k).wb) (R : (shape k).Response) :
    Option ((batch k).Row → (batch k).L) →
      (shape k).Code (Option (((shape k).G × (shape k).I → (batch k).L) × (batch k).L))
  | none => pure none
  | some x => Reads.allLabels K r d R >>= fun c =>
      pure (some (x ∘ (shape k).coord, extract c r.choice (shape k).cands))

theorem inspect_eq {k : ℕ} (K : (shape k).G → (shape k).A → (batch k).KeyCoins)
    (r : (shape k).Receiver) (d : BitVec (batch k).wb) (R : (shape k).Response) :
    Reads.inspect K r d R = Reads.check (branch K r r.choice) d R >>= inspectK K r d R := by
  unfold Reads.inspect
  congr 1
  funext o
  cases o <;> rfl

theorem full_labels (k : ℕ) : Function.Surjective (labelsCode k).enc :=
  Wire.full_pi (Wire.full_bits _) _

theorem width_labels : ComputableInPolyTime (fun k => (labelsCode k).width) encUnary encUnary :=
  width_pi (Wire.width_bits label_ppt) Wire.rawRows_ppt

theorem width_deliver :
    ComputableInPolyTime (fun k => (SimState.deliverCode k).width) encUnary encUnary :=
  width_prod SimState.width_deliverLabels (Wire.width_bits label_ppt)

/-- The labels read back from the raw check word (its tail). -/
def labelsOf (k : ℕ) (xw : List Bool) : (batch k).Row → (batch k).L :=
  fullDec (labelsCode k) (full_labels k) (xw.drop 1)

/-- The `some` word: the labels from the check word, then the extracted difference. -/
def someW (k : ℕ) (cw rw xw : List Bool) : List Bool :=
  true :: (normWord (labelsCode k).width (xw.drop 1) ++ extractW k cw rw)

theorem someW_exact (k : ℕ) (c : (shape k).G → (shape k).A → (shape k).I → (batch k).L)
    (r : (shape k).Receiver) (xw : List Bool) :
    someW k (word (cubeCode k) c) (word (State.receiver k) r) xw =
      word (option (SimState.deliverCode k))
        (some (labelsOf k xw ∘ (shape k).coord, extract c r.choice (shape k).cands)) := by
  rw [opt_some, someW]
  congr 1
  unfold SimState.deliverCode
  rw [word_prod, SimReadsAux.deliver_word, Function.comp_assoc, Equiv.self_comp_symm, Function.comp_id,
    labelsOf, word_fullDec, extractW_exact]
  rfl

theorem someW_ppt {I : Type} {e : I ↪ List Bool} {k : I → ℕ} {cw rw xw : I → List Bool}
    (hk : ComputableInPolyTime k e encUnary) (hc : ComputableInPolyTime cw e encBits)
    (hr : ComputableInPolyTime rw e encBits) (hx : ComputableInPolyTime xw e encBits) :
    ComputableInPolyTime (fun x => someW (k x) (cw x) (rw x) (xw x)) e encBits :=
  bitsCons (const true) (bitsAppend (normWord_ppt (width_labels.comp hk)
    (bitsDropWithInput hx (const 1))) (extractW_ppt hk hc hr))

end InspectAux

open InspectAux

section Programs
variable {Op : Type} [DecidableEq Op] {β : Type} {e : β ↪ List Bool} {κ : β → ℕ}

/-- **X1s2: `Reads.inspect` compiled**, for every fetcher with the canonical gather orders. -/
def Compiled.inspect (F : Fetcher Op e κ) (hF : F.Orders)
    (hκ : ComputableInPolyTime κ e encUnary)
    (K : (b : β) → (shape (κ b)).G → (shape (κ b)).A → (batch (κ b)).KeyCoins)
    (hK : ComputableInPolyTime (fun b => word (SimReadsAux.coinsCode (κ b)) (K b)) e encBits)
    (r : (b : β) → (shape (κ b)).Receiver)
    (hr : ComputableInPolyTime (fun b => word (State.receiver (κ b)) (r b)) e encBits)
    (d : (b : β) → BitVec (batch (κ b)).wb)
    (hd : ComputableInPolyTime (fun b => word (bvCode (batch (κ b)).wb) (d b)) e encBits)
    (R : (b : β) → (shape (κ b)).Response)
    (hR : ComputableInPolyTime (fun b => word (Wire.response (κ b)) (R b)) e encBits) :
    Compiled F (fun b => option (SimState.deliverCode (κ b)))
      (fun b => Reads.inspect (K b) (r b) (d b) (R b)) :=
  have p₁ := ComputableInPolyTime.fst e encBits
  have p₂ := ComputableInPolyTime.fst (encProd e encBits) encBits
  have hκ₁ := hκ.comp p₁
  have hb : ComputableInPolyTime (fun b => word (State.receiver (κ b))
      (branch (K b) (r b) (r b).choice)) e encBits :=
    (branchRcvW_ppt hκ hr hK (bitsTakeWithInput hr (unary_mul' (n_ppt.comp hκ) (const 2)))).of_enc_eq
      fun b => congrArg encBits (by
        simp only [Function.comp_apply]
        rw [choice_take, branchRcvW_exact])
  -- the `some` branch: all the labels, then the word map
  have hP := Compiled.map (ext F)
    (Compiled.allLabels (ext F) (ext_orders hF) hκ₁ (fun c => K c.1) (hK.comp p₁)
      (fun c => r c.1) (hr.comp p₁) (fun c => d c.1) (hd.comp p₁) (fun c => R c.1) (hR.comp p₁))
    (fun c cube => some (labelsOf (κ c.1) c.2 ∘ (shape (κ c.1)).coord,
      extract cube (r c.1).choice (shape (κ c.1)).cands))
    (fun z => someW (κ z.1.1) z.2 (word (State.receiver (κ z.1.1)) (r z.1.1)) z.1.2)
    (someW_ppt (hκ₁.comp p₂) (ComputableInPolyTime.snd (encProd e encBits) encBits)
      (hr.comp (p₁.comp p₂)) ((ComputableInPolyTime.snd e encBits).comp p₂))
    fun c cube => someW_exact (κ c.1) cube (r c.1) c.2
  -- the `none` branch
  have hQ := Compiled.pure (ext F) (code := fun c => option (SimState.deliverCode (κ c.1)))
    (fun c => (none : Option (((shape (κ c.1)).G × (shape (κ c.1)).I → (batch (κ c.1)).L) ×
      (batch (κ c.1)).L)))
    (((bitsReplicate false).comp (unary_add' (const 1) (width_deliver.comp hκ₁))).of_enc_eq
      fun c => congrArg encBits (option_none_word _))
  have hc : ComputableInPolyTime (fun c : β × List Bool => decide (c.2.headD false = true))
      (encProd e encBits) encBool :=
    (bitsGetDWithInput (ComputableInPolyTime.snd e encBits) (const 0) false).of_enc_eq fun c =>
      congrArg encBool (by rcases c with ⟨_, _ | ⟨x, w⟩⟩ <;> simp)
  have hI := Compiled.ite (ext F) (fun c => c.2.headD false = true) hc hP hQ
  Compiled.ofEq F
    (Compiled.bind F (Compiled.check F hF hκ (fun b => branch (K b) (r b) (r b).choice) hb d hd R hR)
      (fun b => inspectK (K b) (r b) (d b) (R b)) hI.run hI.ppt fun b y => by
        rw [hI.exact]
        dsimp only
        cases y with
        | none =>
          rw [if_neg (by rw [opt_head]; exact Bool.false_ne_true)]
          rfl
        | some x =>
          rw [if_pos (by rw [opt_head]; rfl)]
          have hx : labelsOf (κ b) (word (option ((bitsCode (label (κ b))).pi (rawRows (κ b))))
              (some x)) = x := by
            rw [labelsOf, opt_some, List.drop_one, List.tail_cons]
            exact fullDec_word _ _ _
          change word _ <$> F.interp b ((fun cube => some (labelsOf (κ b) _ ∘ (shape (κ b)).coord,
            extract cube (r b).choice (shape (κ b)).cands)) <$> Reads.allLabels (K b) (r b) (d b) (R b)) = _
          rw [hx]
          exact congrArg (fun p => word (option (SimState.deliverCode (κ b))) <$> F.interp b p)
            (map_eq_bind_pure_comp _ _ _))
    fun b => (inspect_eq (K b) (r b) (d b) (R b)).symm

end Programs

/-- **X1s2: the D0 sender programs** of the corrupt-sender controller branch: the compiled
`inspect` and the request word of the programming batch `submit (Encoding.writes f z K)`. -/
def senderPrograms : CtrlSender.SenderPrograms where
  inspect F hF hκ K hK r hr d hd R hR := Compiled.inspect F hF hκ K hK r hr d hd R hR
  writesReq := InspectAux.writesReq
  writesReq_ppt := InspectAux.writesReq_ppt
  writesReq_exact := InspectAux.writesReq_exact

end QromOT.BatchOT.Grouped.Lattice.Certified
