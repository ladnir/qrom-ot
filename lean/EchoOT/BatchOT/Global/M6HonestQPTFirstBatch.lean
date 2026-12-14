import EchoOT.BatchOT.Global.M6HonestQPTFirstRowPPT

/-! Both adaptive batches and digest of the receiver's actual first flight. -/

noncomputable section
set_option backward.isDefEq.respectTransparency false
namespace EchoOT.BatchOT.Global.M6HonestQPTFirst

open Cslib Cslib.Quantum Cslib.Probability Cslib.Crypto.Protocols.UC Cslib.Crypto.Protocols.UC.Quantum
open EchoOT.BatchOT EchoOT.BatchOTq M6NetworkCodecs M6HonestQPTState M6NetworkPorts
open M6HonestQPTFrame (FieldWidths)
open M6HonestQPTAddrWord M6HonestQPTReadWord M6HonestQPTField
open M6HonestQPTRecord M6HonestQPTSparse M6HonestQPTOrder ReceiverHonestProgram
open Turing.MultiTapeTM ComputableInPolyTime

variable {Sid : Type} [Session Sid] {F : ℕ → Params}
  {D : ∀ k, Fields (F k)} {T : ∀ k, TapeFields (F k)}

def initial (sid : Sid) (k : ℕ) (tape : Word) : List Word :=
  let rows := List.range (Fintype.card (F k).Row)
  physicalBatch sid (GlobalLayout.addressBits (F k) Sid)
    (rows.map (setupAddr (F k)) ++ rows.map (fun j => fAddr (T := T) k j tape))

def next (sid : Sid) (R : ReadFields F sid) (A : Algebra F D) (B : Crypto F D T)
    (k : ℕ) (tape : Word) (hist : List Word) : List Word :=
  physicalBatch sid (GlobalLayout.addressBits (F k) Sid) ((List.range (Fintype.card (F k).Row)).map
    (fun j => hAddr sid R A B k j tape hist))

def finish (sid : Sid) (R : ReadFields F sid) (A : Algebra F D) (B : Crypto F D T)
    (k : ℕ) (tape : Word) (hist : List Word) : Word :=
  ((List.range (Fintype.card (F k).Row)).map (fun j => outputRow sid R A B k j tape hist)).flatten

private theorem range_map {X : Type} (n : ℕ) (f : ℕ → X) :
    (List.range n).map f = (List.finRange n).map (fun j => f j.val) := by
  change _ = (List.ofFn id).map (fun j : Fin n => f j.val)
  rw [List.map_range_eq_ofFn,List.map_ofFn]
  rfl

theorem initial_exact (sid : Sid) (k : ℕ) (r : RecvCoins (F k)) :
    initial (T := T) sid k (word (recvCoins (F k) (T k) (D k)) r) =
      (readOrder (flight1Reads r)).map (keyWord sid) := by
  unfold initial
  dsimp only
  rw [range_map,range_map,← M6HonestQPTAddresses.first_eq,← physicalBatch_exact]
  congr 1
  let es := (List.finRange (Fintype.card (F k).Row)).map (F k).rowEnum.symm
  have he : M6HonestQPTAddresses.first r =
      (es.map fun i => ⟨.setupRow,i⟩) ++ (es.map fun i => ⟨.addrF,(i,r.b i,r.z i)⟩) := rfl
  rw [he,List.map_append]
  congr 1
  · simp only [es,List.map_map, Function.comp_def]
    apply List.map_congr_left
    intro i _
    simpa only [Equiv.apply_symm_apply] using setupAddr_exact (F k) ((F k).rowEnum.symm i)
  · simp only [es,List.map_map, Function.comp_def]
    apply List.map_congr_left
    intro i _
    simpa only [Equiv.apply_symm_apply] using fAddr_exact (D := D) (T := T) k r ((F k).rowEnum.symm i)

theorem next_exact (sid : Sid) (R : ReadFields F sid) (A : Algebra F D) (B : Crypto F D T)
    (k : ℕ) (r : RecvCoins (F k)) (t : List (Entry (F k))) :
    next sid R A B k (word (recvCoins (F k) (T k) (D k)) r) (t.map (entry sid)) =
      (readOrder (flight1Reads₂ r (table (R.fallback k) t))).map (keyWord sid) := by
  unfold next
  rw [range_map,← M6HonestQPTAddresses.first₂_eq,← physicalBatch_exact]
  congr 1
  let bank := table (R.fallback k) t
  let es := (List.finRange (Fintype.card (F k).Row)).map (F k).rowEnum.symm
  have he : M6HonestQPTAddresses.first₂ r bank =
      (es.map fun i => ⟨.addrH,(i,r.b i,Receiver.key bank r i - bank.addrF i (r.b i) (r.z i),r.d i)⟩) := rfl
  rw [show M6HonestQPTAddresses.first₂ r (table (R.fallback k) t) = _ from he]
  simp only [es,List.map_map,Function.comp_def]
  apply List.map_congr_left
  intro i _
  simpa only [Equiv.apply_symm_apply] using hAddr_exact sid R A B k r ((F k).rowEnum.symm i) t

theorem finish_exact (sid : Sid) (R : ReadFields F sid) (A : Algebra F D) (B : Crypto F D T)
    (k : ℕ) (r : RecvCoins (F k)) (t : List (Entry (F k))) :
    finish sid R A B k (word (recvCoins (F k) (T k) (D k)) r) (t.map (entry sid)) =
      word (flight1Code (F k)) (Receiver.flight1 (table (R.fallback k) t) r) := by
  unfold finish
  rw [range_map]
  change _ = word (((F k).keyCode.prod ((F k).padCode.pi 2)).pi (Fintype.card (F k).Row))
    (fun i => Receiver.flight1 (table (R.fallback k) t) r ((F k).rowEnum.symm i))
  rw [M6SimQPT.packed_vector]
  congr 1
  apply List.map_congr_left
  intro i _
  simpa only [Equiv.apply_symm_apply] using outputRow_exact sid R A B k r ((F k).rowEnum.symm i) t

/-- The first flight reads exactly these staged key dependencies, including
failed raw-value decodes that consult the newest initialized entry. -/
theorem keys_exact (sid : Sid) (R : ReadFields F sid) (A : Algebra F D) (B : Crypto F D T)
    (k limit : ℕ) (r : RecvCoins (F k)) :
    let tape := word (recvCoins (F k) (T k) (D k)) r
    staged sid 1 R k (initial (T := T) sid k tape) (next sid R A B k tape) (finish sid R A B k tape) =
      word (flight1Code (F k)) <$> ProbOracleComp.simulate (rawInterpret (F k) sid 1 limit)
        (readValue (R.fallback k) (flight1Reads r) (flight1Reads₂ r) (fun t => Receiver.flight1 t r)) := by
  dsimp only
  rw [initial_exact]
  exact staged_exact sid 1 R k limit _ _ _ _ _ _
    (fun t => next_exact sid R A B k r t) (fun t => finish_exact sid R A B k r t)

end EchoOT.BatchOT.Global.M6HonestQPTFirst
