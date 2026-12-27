import QromOT.Grouped.EightPublicCells
noncomputable section
namespace QromOT.BatchOT.Grouped.Eight.Suite.Encoding
open Cslib Cslib.Quantum Cslib.Crypto.Protocols.UC Cslib.Crypto.Protocols.UC.Quantum
open Cslib.Crypto.Protocols.UC.Quantum.ProgrammableRO (State)
open Protocol QromOT.BatchOTq QromOT.BatchOT.Grouped.Eight.Ring
set_option synthInstance.maxSize 3000
set_option maxHeartbeats 1500000
variable {S : Suite}

namespace PublicRun
open Honest
open Finset Cslib.Probability.PMF
open scoped Classical BigOperators
local notation "𝒰" => Cslib.Probability.PMF.uniformOfFintype


open Transcript.LateSlots (Odd Tags Outputs overlay)
variable (T : S.Book) (s : S.TapeS) (k : S.KeysMsg) (r : Rows S.G) (L : Body S.G)
    (u : Correction S.n) (f : S.InputPairs → S.InputPairs)
    (U : Tags S) (V : Outputs S) (δ : Odd S) (w : S.J → Bit) (p : Fin S.n → Msg)

def openBook : Script S :=
  let c := rho (table T) k L
  let tag := fun j v => if v = S.π (tagBase T k r L j)
    then U (s.η,c,j,v,tagBase T k r L j) else w j
  let mask := fun j v => if v = S.π (outBase (S := S) r u j)
    then V (s.ζ,j,v,outBase (S := S) r u j) else p j
  ⟨k,(L,tag),fun _ => u,fun _ m =>
    (s.ζ,fun j h => f m j h + mask j (h + u.2 j))⟩

theorem toggle (x y : Bit) : x = y ∨ x = y + 1 := by revert x y; decide

theorem off_lam (z : Seed) : lam S.π δ.val (S.π z + 1) z = z + δ.val := by
  have e : ∀ a : Bit, a + 1 + a = 1 := by decide
  simp [lam,e]

theorem tag_value (j : S.J) (v : Bit) :
    let z := tagBase T k r L j
    let c := rho (table T) k L
    ((ts T s k r L δ).write U w) (s.η,c,j,v,lam S.π δ.val v z) =
      if v = S.π z then U (s.η,c,j,v,z) else w j := by
  let z := tagBase T k r L j
  dsimp only
  rcases toggle v (S.π z) with rfl | rfl
  · rw [ite_eq_left rfl,show lam S.π δ.val (S.π z) z = z by simp [lam,zmod2_add_self]]
    apply Slice.miss
    intro i h
    obtain rfl : i = j := congrArg (fun x => x.2.2.1) h
    exact zmod2_succ_ne _ (congrArg (fun x => x.2.2.2.1) h)
  · rw [ite_eq_right (zmod2_succ_ne _),off_lam]
    exact (ts T s k r L δ).at_cell U w j

theorem out_value (j : Fin S.n) (v : Bit) :
    let z := outBase (S := S) r u j
    ((os s r u δ).write V p) (s.ζ,j,v,lam S.π δ.val v z) =
      if v = S.π z then V (s.ζ,j,v,z) else p j := by
  let z := outBase (S := S) r u j
  dsimp only
  rcases toggle v (S.π z) with rfl | rfl
  · rw [ite_eq_left rfl,show lam S.π δ.val (S.π z) z = z by simp [lam,zmod2_add_self]]
    apply Slice.miss
    intro i h
    obtain rfl : i = j := congrArg (fun x => x.2.1) h
    exact zmod2_succ_ne _ (congrArg (fun x => x.2.2.1) h)
  · rw [ite_eq_right (zmod2_succ_ne _),off_lam]
    exact (os s r u δ).at_cell V p j

theorem exchange_slots :
    visible (changed T s k r L u U V δ w p) s k r L u f δ =
      openBook T s k r L u f U V w p := by
  unfold visible fixed openBook payloadAt
  dsimp only
  congr 1
  · exact Prod.ext rfl (funext fun j => funext fun v => tag_value T s k r L U δ w j v)
  · exact funext fun _ => funext fun m => Prod.ext rfl (funext fun j => funext fun h =>
      congrArg (f m j h + ·) (out_value s r u V δ p j (h + u.2 j)))

end PublicRun
end QromOT.BatchOT.Grouped.Eight.Suite.Encoding
