import QromOT.Efficiency.Sampling.PrivateTwice

/-! # Packing the true labels and correction bits in the passive test -/

noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2000000
namespace QromOT.BatchOT.Global.CertifiedPrivate

open Cslib Cslib.Crypto.Protocols.UC.Quantum Turing.MultiTapeTM ComputableInPolyTime
open QromOT.BatchOTq AuthenticatedLayout SessionRouting Compact
open HonestQPTSparse HonestQPTRecord HonestQPTSender
open CertifiedNetworkPorts CertifiedNetworkCodecs HonestQPTState HonestQPTField HonestQPTReadWord
open HonestQPTFrame (FieldWidths)
open HonestQPTTags (CheckIndex tagVector)
open HonestQPTFirst (LocalWidths)

variable {Sid : Type} [Session Sid] {sid : Sid} {X : Type} {enc : X ↪ List Bool}
  {F : ℕ → Params} {k : X → ℕ} {tab : ∀ x, Sid → FixedTables.Tables (F (k x))}
  {D : ∀ k, Fields (F k)} {T : ∀ k, TapeFields (F k)}

open HonestQPTFrame (tapeRow tapeRow_lift tapeRow_exact)
open HonestQPTPayload QromOT.BatchOT.Passive QromOT.BatchOTq.Passive

theorem labels_ppt (A : Algebra F D) (w : FieldWidths F D T)
    {c : ∀ x, SendCoins (F (k x))} {b : ∀ x, (F (k x)).Row → ZMod 2} {δ : ∀ x, (F (k x)).L}
    (hk : ComputableInPolyTime k enc encUnary)
    (hl : ComputableInPolyTime (fun x => word (rows (F (k x)) (F (k x)).labCode) (c x).r) enc encBits)
    (hb : ComputableInPolyTime (fun x => word (rows (F (k x)) zmod2Code) (b x)) enc encBits)
    (hd : ComputableInPolyTime (fun x => word (F (k x)).labCode (δ x)) enc encBits) :
    ComputableInPolyTime (fun x => word (rows (F (k x)) (F (k x)).labCode)
      (trueLabels (c x) (b x) (δ x))) enc encBits := by
  let p := fst enc encUnary
  let j := snd enc encUnary
  have m := addMasked_lift A (hk.comp p)
    (tapeRow_lift w.label (hk.comp p) j (hl.comp p))
    (tapeRow_lift (c := fun _ => zmod2Code) (const _) (hk.comp p) j (hb.comp p))
    (hd.comp p)
  refine SimQPT.packed_vector_ppt (fun x => (F (k x)).labCode)
    (fun x i => trueLabels (c x) (b x) (δ x) ((F (k x)).rowEnum.symm i))
    (w.rows.comp hk) _ m ?_
  intro x i
  obtain ⟨j,rfl⟩ := (F (k x)).rowEnum.surjective i
  simp only [Function.comp_apply,tapeRow_exact,addMasked_word,Equiv.symm_apply_apply,trueLabels]

theorem corr_ppt (A : Algebra F D) (B : Crypto F D T) (w : FieldWidths F D T)
    {ab : ∀ x, (F (k x)).OutSeed} {lab : ∀ x, (F (k x)).Row → (F (k x)).L}
    (hk : ComputableInPolyTime k enc encUnary)
    (ha : ComputableInPolyTime (fun x => word (D (k x)).outSeed (ab x)) enc encBits)
    (hl : ComputableInPolyTime (fun x => word (rows (F (k x)) (F (k x)).labCode) (lab x)) enc encBits) :
    ComputableInPolyTime (fun x => word (choice (F (k x))) (labCorr (ab x) (lab x))) enc encBits := by
  let p := fst enc encUnary
  have h := A.parity.lift (hk.comp p) (outAgg_lift A B w (hk.comp p) (snd enc encUnary)
    (ha.comp p) (hl.comp p))
  refine SimQPT.packed_vector_ppt (fun _ => zmod2Code)
    (fun x => labCorr (ab x) (lab x)) (w.n.comp hk) _ h ?_
  intro x j
  simp only [Function.comp_apply,outAgg_exact,A.parity.exact,labCorr]

end QromOT.BatchOT.Global.CertifiedPrivate
