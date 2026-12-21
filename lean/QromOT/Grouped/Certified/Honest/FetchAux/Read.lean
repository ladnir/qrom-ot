import QromOT.Grouped.Certified.Honest.Typed
import QromOT.Efficiency.Honest.ReadWord

/-! # X2r: the typed coherent read as one public read on words

`honestTyped sid (p, i) x` is the four-query read `(encoding k).read sid i x` (load the address,
evaluate at the stamped origin `⟨sid, some i⟩`, measure, unload), after the elementary rewrite
(`replace load`), the component installation and CSLib lowering.

* `component_load`: installing the component does not touch a constant-XOR load (device ops);
* `read_stamped`: after both rewrites the read is the binary `ReceiverBasisRead.readWord` with
  the stamped evaluation, followed by the explicit decoder `(encoding k).decode x` (D0b);
* `honestTyped_map`: hence every postprocessing `f` of the typed read that factors through the
  answer word (`f (decode x z) = g (List.ofFn z)`) is `g` after the uniform public read
  `honestPort sid i k init` of the binary development (`readPort` on channel `false`, the
  stamped evaluation request `evalRequest sid i`, the gate wires `0, …, gate k - 1`), at the
  canonical initial register word.
-/
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1600000
set_option synthInstance.maxSize 4096
namespace QromOT.BatchOT.Grouped.Lattice.FourWay
open Cslib Cslib.Quantum Cslib.Crypto Cslib.Probability Cslib.Crypto.Protocols.UC
open Cslib.Crypto.Protocols.UC.Quantum Cslib.Crypto.Protocols.UC.Quantum.Computational
open QromOT.BatchOTq QromOT.BatchOT.Grouped.Shape QromOT.BatchOT.Grouped.Shape.Encoding
open FS.Growing FS.Growing.Regev Certified
open Turing.MultiTapeTM DepWordInterface
open QromOT.BatchOT.Global.CertifiedSimLower QromOT.BatchOT.Global.BasisGates

section Component
variable {I Q V : Type} {B L : Q → Type} (D : Set I)

/-- Installing the component passes device operations through. -/
theorem component_emit {n : ℕ} (e : Fin n ↪ V) (l : List (Fin n)) :
    ProbOracleComp.simulate (Quantum.GlobalPort.component (B := B) (L := L) D)
      (Global.BasisGates.emit e l) = Global.BasisGates.emit e l := by
  induction l with
  | nil => rfl
  | cons i l ih =>
    simp only [Global.BasisGates.emit, ProbOracleComp.simulate_bind,
      ProbOracleComp.simulate_query, ih]
    rfl

/-- Installing the component does not touch a lowered constant-XOR load. -/
theorem component_load {n : ℕ} (e : Fin n ↪ V) (v : Fin n → Bool) :
    ProbOracleComp.simulate (Quantum.GlobalPort.component (B := B) (L := L) D) (load e v) =
      load e v :=
  component_emit D e _

end Component

variable {Sid : Type} [Global.Session Sid] [DecidableEq Sid] (sid : Sid)
open Cslib.Crypto.Protocols.UC.GlobalPort (Stamped Inside)
open Cslib.Crypto.Protocols.UC.ProgrammableRO (Position)
open Cslib.Crypto.Protocols.UC.Quantum.ProgrammableRO (held)

/-- The stamped ports of the honest read at parameter `k` (after the component installation). -/
abbrev ReadSpec (Sid : Type) [Global.Session Sid] [DecidableEq Sid] (k : ℕ) :=
  QPorts ((encoding (Sid := Sid) k).Scratch ⊕ Empty)
    (Stamped (Position Sid 2) ((encoding (Sid := Sid) k).setupL 0))
    (Stamped (Position Sid 2) (setupR (shape k)))

/-- **The read after the elementary rewrite and the component installation** is the binary
`readWord` at the stamped evaluation, decoded by the explicit decoder. -/
theorem read_stamped (k : ℕ) (i : Fin 2) (x : (shape k).Address) :
    ProbOracleComp.simulate (Quantum.GlobalPort.component _)
      (ProbOracleComp.simulate (replace load) ((encoding (Sid := Sid) k).read sid i x)) =
    (encoding (Sid := Sid) k).decode x <$> ProbOracleComp.simulate (replace load)
      (Global.ReceiverBasisRead.readWord Function.Embedding.inl
        ((encoding (Sid := Sid) k).address.enc (sid, x))
        (fun op => ProbOracleComp.query (spec := ReadSpec Sid k) (.inl op))
        ((fun _ => ()) <$> ProbOracleComp.query (spec := ReadSpec Sid k)
          (.inr ⟨GlobalPort.inside (held sid 2) (⟨⟨sid, some i⟩, rfl⟩, .eval),
            Function.Embedding.inl⟩))) := by
  have hl : ∀ v : Fin ((encoding (Sid := Sid) k).address.width +
      (encoding (Sid := Sid) k).width) → Bool,
      ProbOracleComp.simulate (Quantum.GlobalPort.component (held sid 2))
        (load (W := (encoding (Sid := Sid) k).Scratch ⊕ Empty)
          (L := Inside (held sid 2) ((encoding (Sid := Sid) k).setupL 0))
          (I := Inside (held sid 2) (setupR (shape k))) Function.Embedding.inl v) =
      load Function.Embedding.inl v := fun v => component_load _ _ v
  simp only [Encoding.read, Global.ReceiverBasisRead.readWord, ProbOracleComp.simulate_bind,
    ProbOracleComp.simulate_query, ProbOracleComp.simulate_pure,
    replace_xor, map_bind, map_pure, bind_map_left]
  unfold Quantum.GlobalPort.component at hl
  simp only [Global.CertifiedSimLower.replace, ProbOracleComp.simulate_query,
    Quantum.GlobalPort.component, hl]
  rfl

/-- The public gate width at parameter `k` (address and answer wires). -/
abbrev gate (Sid : Type) [Global.Session Sid] [DecidableEq Sid] (k : ℕ) : ℕ :=
  (encoding (Sid := Sid) k).address.width + (encoding (Sid := Sid) k).width

/-- **The uniform public read** at origin `i` and parameter `k` from the initial register word
`init`: the binary `readPort` on the evaluation channel with the stamped request and the gate
wires in order; it returns the answer part of the measured register. -/
def honestPort (i : Fin 2) (k : ℕ) (init : List Bool) :
    FunctionOracleComp (DeviceOperation ⊕ (setupPort (Sid := Sid)).words.Channel) (List Bool) :=
  readPort (false : (setupPort (Sid := Sid)).words.Channel)
    (encProd encBits (encList encUnary)
      (Global.HonestQPTReadWord.evalRequest sid i, List.range (gate Sid k)))
    (List.range (gate Sid k)) (encoding (Sid := Sid) k).address.width init

/-- **The typed read through the answer word**: a postprocessing of `honestTyped` that factors
through the answer register is the public read `honestPort` at the canonical register word. -/
theorem honestTyped_map (a : PPTParam 2 × Fin 2) (x : (shape a.1.secParam).Address) {β : Type}
    (f : (shape a.1.secParam).Value x → β) (g : List Bool → β)
    (h : ∀ z, f ((encoding (Sid := Sid) a.1.secParam).decode x z) = g (List.ofFn z)) :
    f <$> honestTyped sid a x =
      g <$> honestPort sid a.2 a.1.secParam
        (List.ofFn (Fin.append ((encoding (Sid := Sid) a.1.secParam).address.enc (sid, x))
          (0 : Fin (encoding (Sid := Sid) a.1.secParam).width → Bool))) := by
  unfold honestTyped honestPort
  rw [read_stamped, qLowerWith_map, Functor.map_map]
  have hfg : (fun z => f ((encoding (Sid := Sid) a.1.secParam).decode x z)) = g ∘ List.ofFn :=
    funext h
  rw [hfg, comp_map, Global.HonestQPTRead.lowered_stamped_read]
  have hr : (List.ofFn fun i : Fin (gate Sid a.1.secParam) => (i : ℕ)) =
      List.range (gate Sid a.1.secParam) := by
    simpa using (List.map_range_eq_ofFn (gate Sid a.1.secParam) id).symm
  change g <$> readPort false
    (encProd encBits (encList encUnary) (Global.HonestQPTReadWord.evalRequest sid a.2,
      List.ofFn fun i : Fin (gate Sid a.1.secParam) => 0 + (i : ℕ)))
    (List.ofFn fun i : Fin (gate Sid a.1.secParam) => 0 + (i : ℕ)) _ _ = _
  simp only [Nat.zero_add, hr]

end QromOT.BatchOT.Grouped.Lattice.FourWay
