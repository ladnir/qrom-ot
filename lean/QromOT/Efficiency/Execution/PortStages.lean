import QromOT.Efficiency.Execution.PortBatch

/-! # Adaptive two-stage reads with a parameterized port -/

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


variable (hfetch : IsOraclePPTOn (encProd encUnary encBits) encBits
  (fun p : ℕ × List Bool => fetch p.1 p.2))

def batch (k : ℕ)
    (addrs initial : List (List Bool)) : FunctionOracleComp (DeviceOperation ⊕ Ch) (List (List Bool)) :=
  Prod.snd <$> OracleComp.iterate addrs.length (wordStep (step sid D fetch) k) (addrs,initial)

def staged (k : ℕ)
    (initial : List (List Bool)) (next : List (List Bool) → List (List Bool)) (finish : List (List Bool) → List Bool) :
    FunctionOracleComp (DeviceOperation ⊕ Ch) (List Bool) := do
  let t ← batch sid D fetch k initial []
  finish <$> batch sid D fetch k (next t) t

include hfetch in
theorem staged_ppt
    {α : Type} {input : α ↪ List Bool} {k : α → ℕ} {initial : α → List (List Bool)}
    {next : α → List (List Bool) → List (List Bool)} {finish : α → List (List Bool) → List Bool}
    (hk : ComputableInPolyTime k input encUnary)
    (hi : ComputableInPolyTime initial input (encList encBits))
    (hn : ComputableInPolyTime (fun p : α × List (List Bool) => next p.1 p.2)
      (encProd input (encList encBits)) (encList encBits))
    (hf : ComputableInPolyTime (fun p : α × List (List Bool) => finish p.1 p.2)
      (encProd input (encList encBits)) encBits) :
    IsOraclePPTOn input encBits (fun a => staged sid D fetch (k a) (initial a) (next a) (finish a)) := by
  have h₁ := batch_ppt sid D fetch hfetch hk hi (ComputableInPolyTime.const [])
  let ep := encList encBits
  have hp := ComputableInPolyTime.fst input ep
  have h₂ := batch_ppt sid D fetch hfetch (hk.comp hp) hn (ComputableInPolyTime.snd input ep)
  have h₃ : ComputableInPolyTime (fun a : (α × List (List Bool)) × List (List Bool) => finish a.1.1 a.2)
      (encProd (encProd input ep) ep) encBits :=
    hf.comp (((ComputableInPolyTime.fst (encProd input ep) ep).fst').prod
      (ComputableInPolyTime.snd (encProd input ep) ep))
  exact h₁.bind_with (h₂.map_with (f := fun (a : α × List (List Bool)) u => finish a.1 u) h₃)

omit [DecidableEq Ch] in
/-- Batch placement receives actual ordered address lists and all result
packing is a deterministic operation on the same sparse table view. -/
theorem staged_exact
    (k : ℕ) (interpret : (q : ReceiverPhysicalTrigger.Action (F k)) →
      FunctionOracleComp (DeviceOperation ⊕ Ch) (ReceiverPhysicalTrigger.ActionSpec (F k) q))
    (he : ∀ x, fetch k (keyWord sid x) =
      List.ofFn <$> interpret (.inl ⟨.main,code (F k).Addr x⟩)) {β : Type} (enc : β → List Bool)
    (A : Finset (F k).Addr) (B : (F k).Table → Finset (F k).Addr) (f : (F k).Table → β)
    (next : List (List Bool) → List (List Bool)) (finish : List (List Bool) → List Bool)
    (hn : ∀ t, next (t.map (entry sid)) = (readOrder (B (table (D.fallback k) t))).map (keyWord sid))
    (hf : ∀ t, finish (t.map (entry sid)) = enc (f (table (D.fallback k) t))) :
    staged sid D fetch k ((readOrder A).map (keyWord sid)) next finish =
      enc <$> ProbOracleComp.simulate interpret (readValue (D.fallback k) A B f) := by
  rw [staged_eq,ProbOracleComp.simulate_bind,map_bind]
  unfold staged batch
  have h₁ := exactBatch sid D fetch k (readOrder A) [] interpret he
  simp only [List.map_nil] at h₁
  simp only [List.length_map]
  rw [h₁,bind_map_left]
  apply bind_congr
  intro t
  rw [hn,List.length_map,exactBatch sid D fetch k _ t interpret he,Functor.map_map]
  simp only [bind_pure_comp,hf,ProbOracleComp.simulate_map,Functor.map_map]

end QromOT.BatchOT.Global.CertifiedPortBatch
