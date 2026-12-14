import QromOT.Efficiency.Honest.ReadStages

/-! # Batched sparse reads under a different UC caller -/

noncomputable section
set_option backward.isDefEq.respectTransparency false
namespace QromOT.BatchOT.Global.CertifiedPortBatch

open Cslib Cslib.Quantum Cslib.Probability Cslib.Crypto.Protocols.UC Cslib.Crypto.Protocols.UC.Quantum
open QromOT.BatchOTq SessionRouting GlobalLayout BasisGates CertifiedSimLower
open Turing.MultiTapeTM ComputableInPolyTime DepWordInterface
open HonestQPTAtomic HonestQPTRecord HonestQPTSparse

variable {Sid : Type} [Session Sid]


open HonestQPTReadWord ReceiverHonestProgram
variable {Ch : Type} [DecidableEq Ch] {F : ℕ → Params}
  (sid : Sid) (D : ReadFields F sid)
  (fetch : ℕ → List Bool → FunctionOracleComp (DeviceOperation ⊕ Ch) (List Bool))

def step (k : ℕ) (key : List Bool) (history : List (List Bool)) :=
  (fun raw => checkedRecord (addressBits (F k) Sid) (F k).w (answerBits (F k))
    key (D.fallbackWord k key) raw history (D.valid k key raw)) <$> fetch k key

omit [DecidableEq Ch] in
theorem exactBatch (k : ℕ) (xs : List (F k).Addr) (t : List (Entry (F k)))
    (interpret : (q : ReceiverPhysicalTrigger.Action (F k)) →
      FunctionOracleComp (DeviceOperation ⊕ Ch) (ReceiverPhysicalTrigger.ActionSpec (F k) q))
    (he : ∀ x, fetch k (keyWord sid x) =
      List.ofFn <$> interpret (.inl ⟨.main,code (F k).Addr x⟩)) :
    Prod.snd <$> OracleComp.iterate xs.length (wordStep (step sid D fetch) k)
      (xs.map (keyWord sid),t.map (entry sid)) =
      List.map (entry sid) <$> ProbOracleComp.simulate interpret
        (cellsSparse (D.fallback k) xs t) := by
  refine wordLoop_eq (keyWord sid) (entry sid) (D.fallback k) k _ _ ?_ xs t
  intro x tr
  simp only [step,D.fallback_exact,D.valid_exact,he,Functor.map_map]
  congr 1
  funext raw
  exact checkedRecord_exact sid (D.fallback k) x tr raw

variable (hf : IsOraclePPTOn (encProd encUnary encBits) encBits
  (fun p : ℕ × List Bool => fetch p.1 p.2))

include hf in
theorem step_ppt
    {α : Type} {input : α ↪ List Bool} {k : α → ℕ}
    (hk : ComputableInPolyTime k input encUnary) :
    IsOraclePPTOn (encProd input (encProd encBits (encList encBits))) encBits
      (fun x : α × List Bool × List (List Bool) => step sid D fetch (k x.1) x.2.1 x.2.2) := by
  let E := encProd input (encProd encBits (encList encBits))
  have hpar : ComputableInPolyTime (fun x : α × List Bool × List (List Bool) => k x.1) E encUnary :=
    hk.comp (ComputableInPolyTime.fst _ _)
  have hx : ComputableInPolyTime (fun x : α × List Bool × List (List Bool) => x.2.1) E encBits :=
    (ComputableInPolyTime.fst _ _).comp (ComputableInPolyTime.snd _ _)
  have hh : ComputableInPolyTime (fun x : α × List Bool × List (List Bool) => x.2.2) E (encList encBits) :=
    (ComputableInPolyTime.snd _ _).comp (ComputableInPolyTime.snd _ _)
  let arg := ComputableInPolyTime.fst E encBits
  exact (hf.preprocess (hpar.prod hx)).map_with
    (checkedRecord_lift (D.addressWidth.comp (hpar.comp arg)) (D.nativeWidth.comp (hpar.comp arg))
      (D.answerWidth.comp (hpar.comp arg)) (hx.comp arg) ((D.fallback_ppt.comp (hpar.prod hx)).comp arg)
      (ComputableInPolyTime.snd _ _) (hh.comp arg)
      (D.valid_ppt.comp ((hpar.comp arg).prod ((hx.comp arg).prod (ComputableInPolyTime.snd _ _)))))

include hf in
theorem batch_ppt
    {α : Type} {input : α ↪ List Bool} {k : α → ℕ} {addrs initial : α → List (List Bool)}
    (hk : ComputableInPolyTime k input encUnary)
    (ha : ComputableInPolyTime addrs input (encList encBits))
    (hi : ComputableInPolyTime initial input (encList encBits)) :
    IsOraclePPTOn input (encList encBits) (fun a =>
      Prod.snd <$> OracleComp.iterate (addrs a).length (wordStep (fun x => step sid D fetch (k x)) a)
        (addrs a,initial a)) := by
  have hsize := (unary_add' (D.addressWidth.comp hk) (D.answerWidth.comp hk)).polyBounded
  exact wordLoop_ppt _ ha hi (step_ppt sid D fetch hf hk) _ hsize
    (by
      intro a key t v hv
      obtain ⟨raw,_,rfl⟩ := OracleComp.mem_supportWith_map_iff.mp hv
      exact checkedRecord_bound _ _ _ _ _ _ _ _ (Nat.le_max_left _ _))

end QromOT.BatchOT.Global.CertifiedPortBatch
