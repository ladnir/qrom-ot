import EchoOT.BatchOT.Global.M6HonestQPTPayloadRow

/-! Actual honest receiver payload reads and packed output. -/

noncomputable section
set_option backward.isDefEq.respectTransparency false
namespace EchoOT.BatchOT.Global.M6HonestQPTPayload

open Cslib Cslib.Quantum Cslib.Probability Cslib.Crypto.Protocols.UC.Quantum
open EchoOT.BatchOT EchoOT.BatchOTq M6NetworkPorts M6NetworkCodecs M6HonestQPTState ReceiverHonestProgram
open M6HonestQPTAddrWord M6HonestQPTReadWord M6HonestQPTField
open M6HonestQPTOrder M6HonestQPTRecord M6HonestQPTSparse
open Turing.MultiTapeTM

variable {Sid : Type} [Session Sid] {F : ℕ → Params}
  {D : ∀ k, Fields (F k)} {T : ∀ k, TapeFields (F k)}

def recvAddrs (sid : Sid) (A : Algebra F D) (B : Crypto F D T)
    (k : ℕ) (seed choice labels salt : Word) : List Word :=
  physicalBatch sid (GlobalLayout.addressBits (F k) Sid)
    ((List.range (F k).n).map (fun j => recvAddr A B k j seed choice labels salt))

def recvPackedOutput (sid : Sid) (R : ReadFields F sid) (A : Algebra F D) (B : Crypto F D T)
    (k : ℕ) (seed choice labels salt cipher : Word) (hist : List Word) : Word :=
  ((List.range (F k).n).map (fun j => recvOutput sid R A B k j seed choice labels salt cipher hist)).flatten

private theorem range_map {X : Type} (n : ℕ) (f : ℕ → X) :
    (List.range n).map f = (List.finRange n).map (fun j => f j.val) := by
  change _ = (List.ofFn id).map (fun j : Fin n => f j.val)
  rw [List.map_range_eq_ofFn,List.map_ofFn]
  rfl

theorem recvAddrs_exact (sid : Sid) (A : Algebra F D) (B : Crypto F D T) (k : ℕ)
    (r : RecvCoins (F k)) (σ : (F k).Choice) (lab : (F k).Row → (F k).L) (Y : (F k).Flight6) :
    recvAddrs sid A B k (word (D k).outSeed r.ab) (word (choice (F k)) σ)
      (word (rows (F k) (F k).labCode) lab) (word (F k).outSaltCode Y.1) =
        (readOrder (outputReads r σ lab Y)).map (keyWord sid) := by
  unfold recvAddrs
  rw [range_map,← M6HonestQPTAddresses.recvPayload_eq,← physicalBatch_exact]
  congr 1
  have h : M6HonestQPTAddresses.recvPayload r σ lab Y = (List.finRange (F k).n).map (fun j =>
      let y := mix ((F k).outRow r.ab j) lab
      (⟨.out,(Y.1,j,σ j + (σ j + (F k).π y),y)⟩ : (F k).Addr)) := by
    change List.map _ ((List.finRange (F k).n).map id) = _
    rw [List.map_id]
  rw [h,List.map_map]
  apply List.map_congr_left
  intro j _
  exact recvAddr_exact A B k j r σ lab Y

abbrev outVector (k : ℕ) (TT : (F k).Table) (r : RecvCoins (F k))
    (σ : (F k).Choice) (lab : (F k).Row → (F k).L) (Y : (F k).Flight6) : (F k).Output :=
  fun j => let y := mix ((F k).outRow r.ab j) lab
    Y.2 j (σ j) + TT.out Y.1 j (σ j + (σ j + (F k).π y)) y

theorem recvPackedOutput_exact (sid : Sid) (R : ReadFields F sid) (A : Algebra F D) (B : Crypto F D T)
    (k : ℕ) (r : RecvCoins (F k)) (σ : (F k).Choice) (lab : (F k).Row → (F k).L) (Y : (F k).Flight6)
    (t : List (Entry (F k))) :
    recvPackedOutput sid R A B k (word (D k).outSeed r.ab) (word (choice (F k)) σ)
      (word (rows (F k) (F k).labCode) lab) (word (F k).outSaltCode Y.1)
      (word (pairs (F k) (D k)) Y.2) (t.map (entry sid)) =
        word (output (F k) (D k)) (outVector k (table (R.fallback k) t) r σ lab Y) := by
  unfold recvPackedOutput output
  rw [range_map,M6SimQPT.packed_vector (D k).message (outVector k (table (R.fallback k) t) r σ lab Y)]
  congr 1
  apply List.map_congr_left
  intro j _
  exact recvOutput_exact sid R A B k j r σ lab Y t

def receive (sid : Sid) (R : ReadFields F sid) (A : Algebra F D) (B : Crypto F D T)
    (k : ℕ) (seed choice labels salt cipher : Word) :
    FunctionOracleComp (DeviceOperation ⊕ Bool) Word :=
  staged sid 1 R k (recvAddrs sid A B k seed choice labels salt) (fun _ => [])
    (recvPackedOutput sid R A B k seed choice labels salt cipher)

theorem receive_exact (sid : Sid) (R : ReadFields F sid) (A : Algebra F D) (B : Crypto F D T)
    (k limit : ℕ) (r : RecvCoins (F k)) (σ : (F k).Choice) (lab : (F k).Row → (F k).L) (Y : (F k).Flight6) :
    receive sid R A B k (word (D k).outSeed r.ab) (word (choice (F k)) σ)
      (word (rows (F k) (F k).labCode) lab) (word (F k).outSaltCode Y.1) (word (pairs (F k) (D k)) Y.2) =
      (fun o => o.elim [] (word (output (F k) (D k)))) <$>
        ProbOracleComp.simulate (rawInterpret (F k) sid 1 limit) (OTReal.decodePayload (R.fallback k) r σ lab Y) := by
  rw [receive,recvAddrs_exact,OTReal.decodePayload]
  apply staged_exact
  · intro t
    have he := readOrder_perm (∅ : Finset (F k).Addr)
    simp only [Finset.toList_empty] at he
    rw [he.eq_nil,List.map_nil]
  · intro t
    exact recvPackedOutput_exact sid R A B k r σ lab Y t

end EchoOT.BatchOT.Global.M6HonestQPTPayload
