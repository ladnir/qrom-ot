import QromOT.Security.FiatShamir.Receiver.Bounded

/-! # A coherent query with one prescribed Fiat–Shamir answer -/
noncomputable section
namespace QromOT.BatchOT.FS.ChallengePatch
open QromOT.BatchOTq Cslib Cslib.Quantum Cslib.Quantum.CompressedOracle
open Cslib.Crypto.Protocols.UC Cslib.Crypto.Protocols.UC.Quantum RoutedOracle
variable {P : Params}

abbrev Patch (P : Params) := Option (Digests P × P.Seed)
abbrev WiresFor (P : Params) := Fin (bits (Digests P) + bits P.Seed)
abbrev L (P : Params) (_ : Patch P) := WiresFor P
abbrev E (P : Params) (_ : Patch P) := Unit

def write (patch : Patch P) (x : Digests P) : Option P.Seed :=
  patch.bind (fun (a,v) => if x = a then some v else none)

def patched (patch : Patch P) (T : Digests P → P.Seed) (x : Digests P) : P.Seed := (write patch x).getD (T x)

theorem patched_some (a : Digests P) (v : P.Seed) (T : Digests P → P.Seed) :
    patched (some (a,v)) T = Function.update T a v := by
  funext x
  by_cases h : x = a <;> simp [patched,write,Function.update,h]

abbrev SeedL (P : Params) := Port.Lend (X := Digests P) (bits (Digests P)) (bits P.Seed)
abbrev SeedR (P : Params) := Port.Reply (fun _ : Digests P => P.Seed)

def controller (P : Params) : QMachine Empty (SeedL P) (SeedR P) (L P) (E P) where
  State := Unit
  init := pure ()
  handle p := StateT.lift do
    let _ ← ProbOracleComp.query (spec := QPorts _ (SeedL P) (SeedR P))
      (.inr ⟨.query (fun x => (write p x).isSome),Function.Embedding.inr⟩)
    ProbOracleComp.query (spec := QPorts _ (SeedL P) (SeedR P))
      (.inl ⟨_,Function.Embedding.inr,.unitary (xorGate (Compact.writeAnswer (Oracles.seedEnc P)
        (decode (Digests P)) (write p)))⟩)

variable [Nonempty P.Seed]
abbrev eager (P : Params) [Nonempty P.Seed] := (controller P).comp (Oracles.seedTable P)
abbrev compressed (P : Params) [Nonempty P.Seed] := (controller P).comp (Oracles.seedCompressed P)

def fused (P : Params) [Nonempty P.Seed] : Compact.Parallel.Closed (Empty ⊕ Empty) (L P) (E P) where
  State := (eager P).State
  init := (eager P).init
  handle p := fun st => do
    let _ ← Compact.gateCall Function.Embedding.inr
      (xorGate (onBits (fun a : Digests P => code P.Seed (patched p st.2 a))))
    return ((),st)

omit [Nonempty P.Seed] in
private theorem mulGate (p : Patch P) (T : Digests P → P.Seed) :
    xorGate (Compact.writeAnswer (Oracles.seedEnc P) (decode (Digests P)) (write p)) *
      xorGate (typedTableAnswer (Oracles.seedEnc P) (routedAddr (decode (Digests P)) (fun x => (write p x).isSome)) T) =
    xorGate (onBits (fun a : Digests P => code P.Seed (patched p T a))) := by
  rw [Compact.write_gate,← routedAddr_false (decode (Digests P)),Oracles.challengeGate]
  rfl

theorem eager_run : Compact.RunEq (eager P) (fused P) := by
  apply Compact.runEq_of_placed_steps (eager P) (fused P) (Equiv.refl _) id
  · exact PMF.map_id _
  · intro W Ref _ _ _ p e st d
    have he : (Equiv.sumCongr (Equiv.refl _) (Equiv.refl (L P p))).toEmbedding.trans e = e := by
      ext x
      cases x <;> rfl
    rw [he]
    change PMF.map id _ = _
    rw [PMF.map_id]
    let w := Function.Embedding.inr.trans e
    change ProbOracleComp.runWith (closedHandler W) (do
      let _ ← Compact.gateCall w (xorGate (typedTableAnswer (Oracles.seedEnc P) (routedAddr
        (decode (Digests P)) (fun x => (write p x).isSome)) st.2))
      let _ ← Compact.gateCall w (xorGate (Compact.writeAnswer (Oracles.seedEnc P) (decode (Digests P)) (write p)))
      pure ((),st)) d =
      ProbOracleComp.runWith (closedHandler W) (do
        let _ ← Compact.gateCall w (xorGate (onBits (fun a : Digests P => code P.Seed (patched p st.2 a))))
        pure ((),st)) d
    rw [Compact.run_gate_pair,mulGate]

theorem run : Compact.RunEq (compressed P) (fused P) := by
  have h : Compact.RunEq (Oracles.seedCompressed P) (Oracles.seedTable P) :=
    fun Z ψ => run_compressed_eq_table (decode (Digests P)) (Oracles.seedEnc P) Z ψ
  intro W Ref α _ _ _ Z ψ
  exact (Compact.RunEq.comp h (controller P) Z ψ).trans (eager_run Z ψ)

theorem budget : (compressed P).IsBounded 11 := by
  have h : (controller P).IsBounded 2 := ⟨.pure _ _,fun _ _ =>
    (OracleComp.IsCostBounded.query _).bind (m := 1) fun _ =>
      (OracleComp.IsCostBounded.query _).bind (m := 0) fun _ => OracleComp.IsCostBounded.pure _ _⟩
  exact h.comp (Compact.compressedRO_bound (fun _ : Digests P => P.Seed) (decode (Digests P)) (Oracles.seedEnc P))

end QromOT.BatchOT.FS.ChallengePatch
