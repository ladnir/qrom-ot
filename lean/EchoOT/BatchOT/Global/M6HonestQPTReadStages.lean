import EchoOT.BatchOT.Global.M6HonestQPTLowerSource

/-! Compose the two adaptive sparse batches of an actual readValue call. -/

noncomputable section
set_option backward.isDefEq.respectTransparency false
namespace EchoOT.BatchOT.Global.M6HonestQPTReadWord

open Cslib Cslib.Quantum Cslib.Probability Cslib.Crypto.Protocols.UC.Quantum
open EchoOT.BatchOTq ReceiverHonestProgram
open Turing.MultiTapeTM ComputableInPolyTime
open M6HonestQPTSparse M6HonestQPTRecord

variable {Sid : Type} [Session Sid]

def batch {F : ℕ → Params} (sid : Sid) (i : Fin 2) (D : ReadFields F sid) (k : ℕ)
    (addrs initial : List (List Bool)) : FunctionOracleComp (DeviceOperation ⊕ Bool) (List (List Bool)) :=
  Prod.snd <$> OracleComp.iterate addrs.length (wordStep (readStep sid i D) k) (addrs,initial)

def staged {F : ℕ → Params} (sid : Sid) (i : Fin 2) (D : ReadFields F sid) (k : ℕ)
    (initial : List (List Bool)) (next : List (List Bool) → List (List Bool)) (finish : List (List Bool) → List Bool) :
    FunctionOracleComp (DeviceOperation ⊕ Bool) (List Bool) := do
  let t ← batch sid i D k initial []
  finish <$> batch sid i D k (next t) t

theorem staged_ppt {F : ℕ → Params} (sid : Sid) (i : Fin 2) (D : ReadFields F sid)
    {α : Type} {input : α ↪ List Bool} {k : α → ℕ} {initial : α → List (List Bool)}
    {next : α → List (List Bool) → List (List Bool)} {finish : α → List (List Bool) → List Bool}
    (hk : ComputableInPolyTime k input encUnary)
    (hi : ComputableInPolyTime initial input (encList encBits))
    (hn : ComputableInPolyTime (fun p : α × List (List Bool) => next p.1 p.2)
      (encProd input (encList encBits)) (encList encBits))
    (hf : ComputableInPolyTime (fun p : α × List (List Bool) => finish p.1 p.2)
      (encProd input (encList encBits)) encBits) :
    IsOraclePPTOn input encBits (fun a => staged sid i D (k a) (initial a) (next a) (finish a)) := by
  have h₁ := readBatch_ppt sid i D hk hi (ComputableInPolyTime.const [])
  let ep := encList encBits
  have hp := ComputableInPolyTime.fst input ep
  have h₂ := readBatch_ppt sid i D (hk.comp hp) hn (ComputableInPolyTime.snd input ep)
  have h₃ : ComputableInPolyTime (fun a : (α × List (List Bool)) × List (List Bool) => finish a.1.1 a.2)
      (encProd (encProd input ep) ep) encBits :=
    hf.comp (((ComputableInPolyTime.fst (encProd input ep) ep).fst').prod
      (ComputableInPolyTime.snd (encProd input ep) ep))
  exact h₁.bind_with (h₂.map_with (f := fun (a : α × List (List Bool)) u => finish a.1 u) h₃)

/-- Batch placement receives actual ordered address lists and all result
packing is a deterministic operation on the same sparse table view. -/
theorem staged_exact {F : ℕ → Params} (sid : Sid) (i : Fin 2) (D : ReadFields F sid)
    (k limit : ℕ) {β : Type} (enc : β → List Bool)
    (A : Finset (F k).Addr) (B : (F k).Table → Finset (F k).Addr) (f : (F k).Table → β)
    (next : List (List Bool) → List (List Bool)) (finish : List (List Bool) → List Bool)
    (hn : ∀ t, next (t.map (entry sid)) = (readOrder (B (table (D.fallback k) t))).map (keyWord sid))
    (hf : ∀ t, finish (t.map (entry sid)) = enc (f (table (D.fallback k) t))) :
    staged sid i D k ((readOrder A).map (keyWord sid)) next finish =
      enc <$> ProbOracleComp.simulate (rawInterpret (F k) sid i limit) (readValue (D.fallback k) A B f) := by
  rw [staged_eq,ProbOracleComp.simulate_bind,map_bind]
  unfold staged batch
  have h₁ := readBatch_exact sid i D k (readOrder A) [] limit
  simp only [List.map_nil] at h₁
  simp only [List.length_map]
  rw [h₁,bind_map_left]
  apply bind_congr
  intro t
  rw [hn,List.length_map,readBatch_exact sid i D k _ t limit,Functor.map_map]
  simp only [bind_pure_comp,hf,ProbOracleComp.simulate_map,Functor.map_map]

end EchoOT.BatchOT.Global.M6HonestQPTReadWord
