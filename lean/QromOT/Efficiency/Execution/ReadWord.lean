import QromOT.Efficiency.Execution.XorWord
import QromOT.Efficiency.Simulator.Link.Lower
import CslibFrontier.Computability.Probabilistic.Oracle.Combinators
import CslibFrontier.Computability.Machines.Turing.MultiTape.Internal.PolyTimeListLookup

/-! # Uniform implementation of the public query with clean scratch -/

noncomputable section
namespace QromOT.BatchOT.Global.BasisGates

open Cslib Cslib.Quantum Cslib.Probability Cslib.Crypto.Protocols.UC Cslib.Crypto.Protocols.UC.Quantum
open Turing.MultiTapeTM ComputableInPolyTime OracleLayout CompressedOracle
open SessionRouting CertifiedSimLower

theorem xor_injective {n : ℕ} : Function.Injective (@xorConstGate n) := by
  intro u v h
  have he : xorMat u u (fun _ => false) = xorMat v u (fun _ => false) :=
    congrArg (fun g : Gate n => g.val u (fun _ => false)) h
  rw [xorMat_apply_zero, xorMat_apply_zero, ite_eq_left rfl] at he
  by_contra hne
  simp [Ne.symm hne] at he

variable {W ι : Type} {L I : ι → Type} {c : ι → ℕ} (w : WordInterface I)
    (lend : ∀ i, L i ≃ Fin (c i)) (p : WirePos W) (limit : ℕ)

theorem replace_xor {n : ℕ} (e : Fin n ↪ W) (v : Fin n → Bool) :
    replace (L := L) (I := I) load (.inl ⟨n,e,.unitary (xorConstGate v)⟩) = load e v := by
  have h : ∃ x, xorConstGate v = xorConstGate x := ⟨v,rfl⟩
  rw [replace, dite_eq_left h, ← xor_injective h.choose_spec]

def readAt {Ch : Type} (positions : List ℕ) (a : ℕ) (initial : List Bool)
    (call : FunctionOracleComp (DeviceOperation ⊕ Ch) Unit) :
    FunctionOracleComp (DeviceOperation ⊕ Ch) (List Bool) := do
  loadAt positions initial
  call
  let v ← measureAt positions
  loadAt positions v
  return v.drop a

theorem readAt_ppt {Ch α : Type} [DecidableEq Ch] [Finite Ch] {input : α ↪ List Bool}
    {pos : α → List ℕ} {a : α → ℕ} {init : α → List Bool}
    {call : α → FunctionOracleComp (DeviceOperation ⊕ Ch) Unit}
    (hpos : ComputableInPolyTime pos input (encList encUnary))
    (ha : ComputableInPolyTime a input encUnary) (hi : ComputableInPolyTime init input encBits)
    (hcall : IsOraclePPTOn input encUnit call) :
    IsOraclePPTOn input encBits (fun i => readAt (pos i) (a i) (init i) (call i)) := by
  have hdrop : ComputableInPolyTime (fun i : α × List Bool => i.2.drop (a i.1))
      (encProd input encBits) encBits :=
    (dropUnary (encA := encBool)).comp ((snd input encBits).prod (ha.comp (fst input encBits)))
  refine (loadAt_ppt hpos hi).seq (hcall.seq ((measureAt_ppt hpos).bind_with
    (second := fun i v => loadAt (pos i) v >>= fun _ => pure (v.drop (a i))) ?_))
  exact (loadAt_ppt (hpos.comp (fst input encBits)) (snd input encBits)).seq hdrop.isOraclePPTOn

theorem suffix {a b : ℕ} (z : Word (a+b)) :
    (List.ofFn z).drop a = List.ofFn (xorOutput (a := a) (b := b) z) := by
  apply List.ext_getElem
  · simp
  intro i hi hj
  simp [xorOutput, BitString.sndBits]

theorem lower_read {a b : ℕ} (e : Fin (a+b) ↪ W) (x : Word a)
    (ev : ProbOracleComp (QPorts W L I) Unit) :
    (List.ofFn <$> qLowerWith w lend p limit (ProbOracleComp.simulate (replace load)
      (ReceiverBasisRead.readWord (b := b) e x (fun op =>
        ProbOracleComp.query (spec := QPorts W L I) (.inl op)) ev))) =
    readAt (List.ofFn fun i => p (e i)) a (List.ofFn (Fin.append x (0 : Word b)))
      (qLowerWith w lend p limit (ProbOracleComp.simulate (replace load) ev)) := by
  simp only [ReceiverBasisRead.readWord, ProbOracleComp.simulate_bind,
    ProbOracleComp.simulate_pure, ProbOracleComp.simulate_query, replace_xor,
    qLowerWith_bind, qLowerWith_pure, lower_load, readAt, map_bind, map_pure]
  simp only [replace, ← lower_measure w lend p limit e, bind_map_left, suffix]

open Programmable

def readPort {Ch : Type} (op : Ch) (request : List Bool) (positions : List ℕ)
    (a : ℕ) (initial : List Bool) : FunctionOracleComp (DeviceOperation ⊕ Ch) (List Bool) :=
  readAt positions a initial ((fun _ => ()) <$>
    ProbOracleComp.query (spec := fun _ : (DeviceOperation ⊕ Ch) × List Bool => List Bool)
      (.inr op, request))

/-- One activation of the lowered public read. The decoder's reply has
type Unit, so even an arbitrarily long reply cannot affect the reset. -/
theorem readPort_ppt {Ch α : Type} [DecidableEq Ch] [Finite Ch] {input : α ↪ List Bool}
    (op : Ch) {req init : α → List Bool} {pos : α → List ℕ} {a : α → ℕ}
    (hreq : ComputableInPolyTime req input encBits)
    (hpos : ComputableInPolyTime pos input (encList encUnary))
    (ha : ComputableInPolyTime a input encUnary) (hi : ComputableInPolyTime init input encBits) :
    IsOraclePPTOn input encBits (fun i => readPort op (req i) (pos i) (a i) (init i)) := by
  apply readAt_ppt hpos ha hi
  refine IsOraclePPTOn.of_eq ((IsOraclePPTOn.query_take (Operation := DeviceOperation ⊕ Ch)
    (.inr op) hreq (.const 0)).map (.const ())) fun i => ?_
  rw [Functor.map_map]

/-- The actual typed read, after elementary substitution and CSLib lowering,
is exactly the uniform program above at the interface's stamped request. -/
theorem lower_readPublic {a b : ℕ}
    (u : WordInterface (I ⊕ₒ PublicSpec)) {card : ι ⊕ Public → ℕ}
    (order : ∀ j, (Sum.elim L (PublicLend a b)) j ≃ Fin (card j))
    (e : Fin (a+b) ↪ W) (x : Word a) :
    (List.ofFn <$> qLowerWith u order p limit (ProbOracleComp.simulate (replace load)
      (ReceiverBasisRead.readPublic (OtherL := L) (OtherSpec := I) (b := b) e x))) =
    readPort (u.channel (.inr .eval))
      (encProd encBits (encList encUnary) (u.request (.inr .eval),
        lentPositions p (order (.inr .eval)) e))
      (List.ofFn fun i => p (e i)) a (List.ofFn (Fin.append x (0 : Word b))) := by
  rw [ReceiverBasisRead.readPublic, lower_read, ProbOracleComp.simulate_query, replace,
    qLowerWith, ProbOracleComp.simulate_query, readPort]
  simp only [qLowerQuery, Functor.map_map]

end QromOT.BatchOT.Global.BasisGates
