import EchoOT.BatchOT.Global.ReceiverSaltBound
import EchoOT.BatchOTq.Sender.Energy
import EchoOT.BatchOT.Sender.Proofs.FirstFlight

/-! # Flight-one programming on the coherent global oracle -/
noncomputable section
namespace EchoOT.BatchOT.Global.SenderNonceEnergy
open EchoOT.BatchOT EchoOT.BatchOTq Cslib Cslib.Quantum Finset
open SessionRouting FourPort Programmable
open scoped Classical
variable {P : Params} {Sid : Type} [DecidableEq Sid] {a b : ℕ}

def exposed (L : Layout P Sid a b) (sid : Sid) (x : Word a) : Option P.Addr :=
  if L.decode x = some (sid,.main) then EchoOT.BatchOTq.decode P.Addr (L.address .main x) else none

def slice (L : Layout P Sid a b) (sid : Sid) (n : FirstNonce P) : Set (Word a) :=
  {x | ∃ v, exposed L sid x = some v ∧ v ∈ firstCells n}


private theorem cover (L : Layout P Sid a b) (sid : Sid) (x : Word a) :
    (univ.filter fun n : FirstNonce P => x ∈ slice L sid n).card ≤ firstCover P := by
  classical
  cases h : exposed L sid x with
  | none => simp [slice,h]
  | some v =>
    have hs : ∀ n : FirstNonce P, x ∈ slice L sid n ↔ v ∈ firstCells n := by
      intro n
      change (∃ y, exposed L sid x = some y ∧ _) ↔ _
      rw [h]
      constructor
      · rintro ⟨y,hy,hm⟩
        cases hy
        exact hm
      · exact fun hm => ⟨v,rfl,hm⟩
    simp only [hs]
    exact CorruptSender.Proofs.firstCover P v

def installed (st : State P Sid) (sid : Sid) (n : FirstNonce P)
    (keys : P.Row → ZMod 2 → P.Key) : State P Sid :=
  (installFresh st sid (.sender (firstFlight n) (firstPads n) keys)).2

theorem off (L : Layout P Sid a b) (st : State P Sid) (sid : Sid) (n : FirstNonce P)
    (keys : P.Row → ZMod 2 → P.Key) (fresh : st.registered sid = none) (unused : st.spent sid = false)
    (x : Word a) (hx : x ∉ slice L sid n) :
    answer L (installed st sid n keys) x = answer L st x := by
  let c := Batch.sender (firstFlight n) (firstPads n) keys
  have hw : installed st sid n keys =
      {registered := Function.update st.registered sid (some .sender)
       spent := Function.update st.spent sid true
       tables := Function.update st.tables sid (c.apply (st.tables sid))} := by
    simp [installed,installFresh_success st sid _ fresh unused,program,register,fresh,unused,Batch.role,c]
  rw [hw]
  cases hd : L.decode x with
  | none => simp [answer,hd]
  | some q =>
    rcases q with ⟨j,h⟩
    by_cases eq : j = sid
    · subst j
      cases h with
      | main =>
        have ht := Compact.programFirst_eq_patch (st.tables sid).main (firstFlight n) (firstPads n) keys
        have hm : mainFun P (programFirst (st.tables sid).main (firstFlight n) (firstPads n) keys)
            (L.address .main x) = mainFun P (st.tables sid).main (L.address .main x) := by
          apply mainFun_eq_of_not_mem (D := (↑(firstCells n) : Set P.Addr)) (programFirst_same _ _ keys)
          rintro ⟨v,hv,eq⟩
          apply hx
          exact ⟨v,by simp [exposed,hd,← eq],hv⟩
        simp [answer,hd,c,Batch.apply,portAnswer,← ht,hm]
      | bind => simp [answer,hd,c,Batch.apply,portAnswer]
      | first => simp [answer,hd,c,Batch.apply,portAnswer]
      | challenge => simp [answer,hd,c,Batch.apply,portAnswer]
    · simp [answer,hd,Function.update_of_ne eq]

/-- The energy bound for one coherent global XOR query, including queries
that superpose the target SID with foreign sessions or non-main addresses. -/
theorem install_energy (L : Layout P Sid a b) (st : State P Sid) (sid : Sid)
    (keys : FirstNonce P → P.Row → ZMod 2 → P.Key)
    (fresh : st.registered sid = none) (unused : st.spent sid = false) :
    SumSqBound (fun n : FirstNonce P => (xorGate (answer L (installed st sid n (keys n))) :
      Matrix (Word (a+b)) (Word (a+b)) ℂ) - (xorGate (answer L st) : Matrix _ _ ℂ))
      (2 * √(firstCover P)) := by
  classical
  intro v
  calc
    _ ≤ ∑ n, (2 * ‖inSlice (b := b) (slice L sid n) v‖)^2 :=
      sum_le_sum fun n _ => pow_le_pow_left₀ (by positivity)
        (norm_xorGate_sub_apply_le (off L st sid n (keys n) fresh unused) v) 2
    _ = 2^2 * ∑ n, ‖inSlice (b := b) (slice L sid n) v‖^2 := by
      rw [mul_sum]; exact sum_congr rfl fun _ _ => mul_pow _ _ _
    _ ≤ 2^2 * (firstCover P * ‖v‖^2) :=
      mul_le_mul_of_nonneg_left (Sender.sum_norm_inSlice_sq_le_cover _ (cover L sid) v) (by positivity)
    _ = (2 * √(firstCover P))^2 * ‖v‖^2 := by
      rw [mul_pow,Real.sq_sqrt (Nat.cast_nonneg _),mul_assoc]

end EchoOT.BatchOT.Global.SenderNonceEnergy
