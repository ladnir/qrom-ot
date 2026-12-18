import QromOT.Grouped.ReachCost

/-! # Averaging ciphertext replacement over shared offsets and fresh coins -/
noncomputable section
namespace QromOT.BatchOT.Grouped.Shape.Encoding
open Cslib Cslib.Quantum Cslib.Crypto.Protocols.UC Cslib.Crypto.Protocols.UC.Quantum
open Cslib.Crypto.Protocols.UC.Quantum.ProgrammableRO (State)
open QromOT.BatchOTq
set_option synthInstance.maxSize 2400
set_option maxHeartbeats 900000
variable {P : Params} {S : Shape P}

namespace Transcript
open Finset Cslib.Probability.PMF
open scoped Classical BigOperators
local notation "𝒰" => Cslib.Probability.PMF.uniformOfFintype
open QromOT.BatchOTq.Receiver.Rows

variable {Sid W Ref : Type} [DecidableEq Sid] [Wires W] [Fintype Ref] [DecidableEq Ref]
    (sid : Sid) (E : S.Encoding Sid) (Y : E.CallerProgram W Bool) (ρ : Device W Ref)
    (g : GlobalState S Sid)

variable (H : RowHiding P) (T : S.Table) (s : S.Sender) (h : BitVec P.wb)

def difference (split : Bool) (k : S.First) :=
  if split then gamma T (preview T k h) else s.difference.val

abbrev Vector (S : Shape P) (H : RowHiding P) := S.G × S.H → Coin P H

def sample (S : Shape P) (H : RowHiding P) (enc : ProbComp P.EncCoins) :=
  (samplePi (ι := S.G × S.H) (tailCoins H enc)).eval

def resample (D : ZMod 2 → P.Offset) (w : Vector S H) : S.Sender :=
  {s with offsets := D, coins := fun i j => (w (i,j)).1}

def aux (w : Vector S H) : Tails H S := fun i j => (w (i,j)).2

def keep (hide : Bool) (k : S.First) : S.Keep :=
  if hide then only (S.retain H T k) else fun _ _ => true

def headsAt (split hide : Bool) (D : ZMod 2 → P.Offset) (w : Vector S H) (k : S.First) :=
  packet H T (resample H s D w) k (keep H T hide k) (aux H w)
    (encode T s (difference T s h split k))

def atKey (j : Option S.First) (L : S.First → S.Body) :=
  part sid E Y ρ g keyOf j (switch T (installed T h L)) (normal T s h L)

def point (k : S.First) (L : S.Body) :=
  atKey sid E Y ρ g T s h (some k) (fun _ => L)

theorem at_point (k : S.First) (L : S.First → S.Body) :
    atKey sid E Y ρ g T s h (some k) L = point sid E Y ρ g T s h k (L k) := by
  apply switch_eq
  intro a ha
  obtain rfl := Option.some.inj ha
  exact ⟨rfl,rfl,rfl⟩

variable (enc : ProbComp P.EncCoins) (split hide : Bool)
abbrev HeadReply (S : Shape P) := P.Offset × P.Offset × (S.G × S.H → P.RowCt)

def complete (p : S.Packed) (c : HeadReply S) : S.Body :=
  (s.salt,c.1,c.2.1,Function.curry c.2.2,fun i a => (p i a).2)

theorem offsets_pair (f : (ZMod 2 → P.Offset) → ℝ) :
    (𝔼 D, f D) = 𝔼 u, 𝔼 v, f (P.offset u v) := by
  let e : (ZMod 2 → P.Offset) ≃ P.Offset × P.Offset :=
    { toFun := fun D => (D 0,D 1)
      invFun := fun p => P.offset p.1 p.2
      left_inv := by
        intro D
        funext a
        rcases zmod2_cases a with rfl|rfl <;> simp [Params.offset]
      right_inv := by intro p; simp [Params.offset] }
  rw [← expect_prod (fun p : P.Offset × P.Offset => f (P.offset p.1 p.2))]
  exact Fintype.expect_equiv e _ _ fun D => congrArg f (e.left_inv D).symm

def term (j : Option S.First) :=
  𝔼 D, average (sample S H enc) fun w =>
    atKey sid E Y ρ g T s h j (headsAt H T s h split hide D w)

theorem term_packet [Nonempty P.Offset] (k : S.First) :
    let p := encode T s (difference T s h split k)
    term sid E Y ρ g H T s h enc split hide (some k) =
      average (offsetLaw H enc T k (keep H T hide k) p)
        (fun c => point sid E Y ρ g T s h k (complete s p c)) := by
  dsimp only [term]
  rw [offsets_pair]
  simp only [offsetLaw,headLaw,average_bind,average_uniform,average_map,at_point]
  refine expect_congr rfl fun u _ => expect_congr rfl fun v _ => ?_
  unfold sample
  congr 1


theorem one_term [Nonempty P.Offset] (law : enc.eval = P.encLaw)
    (k : S.First) (r : Strategy S) :
    |term sid E Y ρ g H T s h enc split false (some k) -
      term sid E Y ρ g H T s h enc split true (some k)| ≤
        (reach sid E Y ρ g T r (some k)).toReal * charge H T k := by
  rw [term_packet,term_packet]
  exact close_weighted _ _ (charge_nonneg H T k) ENNReal.toReal_nonneg
    (offset_close H enc T k _ law _) _ (fun _ => ENNReal.toReal_nonneg)
    (fun _ => part_le sid E Y ρ g T r _ _ _)

end Transcript
end QromOT.BatchOT.Grouped.Shape.Encoding
