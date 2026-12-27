import QromOT.Grouped.EightPublicMiddle
import QromOT.Grouped.EightPublicRate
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

open QromOT.BatchOT.Grouped.Eight.Suite.Encoding.Transcript (avg_le)
variable {Sid W Ref : Type} [DecidableEq Sid] [Wires W] [Fintype Ref] [DecidableEq Ref]
    (sid : Sid) (E : S.Encoding Sid) (Y : E.CallerProgram W Bool) (ρ : Device W Ref)
    (B : Base S Sid)
open Transcript.MaskGame.Stop
open QromOT.BatchOT.Grouped.Eight.Ring
variable (T : S.Book) (s : S.TapeS) (k : S.KeysMsg)
    (u : Correction S.n) (f : S.InputPairs → S.InputPairs)

variable (a : Odd S) (c : S.G → Coins) (d : Shifts) (t : Tables S)
def plain : Script S :=
  let H := replyAt T s k
  fixed T s k H.2.1 H.1 H.2.2 u f

def sampledScript := plain T {s with coins := c, difference := a.val} k u f

theorem attach_eq :
    sampledScript (withPads T s d t) s k u f a c =
      story T s k u f a (see T k d c) (FreshPad.read (seeds T k d c) t) := by
  let V := withPads T s d t
  let l := {s with coins := c,difference := a.val}
  let v := FreshPad.read (seeds T k d c) t
  let L := bareBody {s with difference := a.val} (see T k d c) v
  have hk (i) : keys (table V) l k i = groupKeys T k d i := by
    funext z
    refine Prod.ext rfl ?_
    simp [keys,groupKeys,V,l,table,withPads,inject]
  have hd (i) : drawn (table V) l k i = jointDraw T k d i (c i) := by
    unfold drawn
    rw [hk]
    rfl
  have hv : streams (table V) S.parity l k = Function.curry v := by
    funext i j
    unfold streams parts
    rw [hd]
    simp [l,V,v,withPads,table,inject,FreshPad.read,seeds,sample]
  have he : body (table V) S.parity l k l.difference = L := by
    simp only [body,parts,hv,hd]
    rfl
  have hr : Protocol.base (table V) S.parity l k = bareRows S v := by
    exact congrArg (fun m : S.G → Digit → Eight.Vector => fun i : S.G × Index => m i.1 0 i.2) hv
  change plain V l k u f = story T s k u f a (see T k d c) v
  simp only [plain,replyAt,respond,he,hr,story,visible,fixed,delta,payloadAt]
  simp only [V,l,withPads,L,rho,table,inject]

def score (ν : PMF (S.G → Coins)) :=
  𝔼 T, 𝔼 a, average ν fun c => value sid E Y ρ B T (sampledScript T s k u f a c)

theorem score_eq :
    score sid E Y ρ B s k u f (mu S) = 𝔼 T, 𝔼 a, attached sid E Y ρ B T s k u f a := by
  let F := fun (T : S.Book) (a : Odd S) (c : S.G → Coins) =>
    value sid E Y ρ B T (sampledScript T s k u f a c)
  rw [score,Transcript.MaskGame.Stop.redraw s.ξ]
  refine expect_congr rfl fun T _ => ?_
  rw [uniform_slice s.ξ T (fun V => 𝔼 a, average (mu S) (F V a)),expect_comm]
  refine expect_congr rfl fun a _ => ?_
  rw [expect_prod]
  refine expect_congr rfl fun d _ => ?_
  refine Eq.trans (b := 𝔼 t, average (mu S) (F (withPads T s d t) a))
    (Fintype.expect_equiv (Equiv.curry S.G Digit (Seed → Eight.Vector)).symm _ _ fun _ => rfl) ?_
  have h := average_comm (𝒰 (Tables S)) (mu S) (fun t => F (withPads T s d t) a)
  simp only [average_uniform,F,attach_eq] at h
  unfold F
  simp only [attach_eq]
  exact h

def endpointLoss (S : Suite) (Q : ℕ) (ε : ℝ) :=
  ε + (padRate S + Q * 2 / √(Fintype.card Seed))

variable {ν : PMF (S.G → Coins)} {ε : ℝ} {Q : ℕ}
    (hq : OracleComp.IsCostBounded (E.count W) Y Q)
    (near : dist ν (mu S) ≤ ε)

include hq near in
theorem one_side :
    |score sid E Y ρ B s k u f ν - 𝔼 T, 𝔼 a, detached sid E Y ρ B T s k u f a| ≤
      endpointLoss S Q ε := by
  refine (abs_sub_le _ (score sid E Y ρ B s k u f (mu S)) _).trans (add_le_add ?_ ?_)
  · refine avg_le fun T => avg_le fun a => le_trans ?_ near
    apply FreshPad.change_law
    exact fun _ => ⟨ENNReal.toReal_nonneg,toReal_apply_le_one ..⟩
  rw [score_eq,← expect_sub_distrib]
  refine (abs_expect_le ..).trans ((expect_le_expect (g := fun T => charge T k +
    Q * 2 / √(Fintype.card Seed)) fun T _ => avg_le fun a =>
      detach sid E Y ρ B T s k u f a hq).trans ?_)
  rw [expect_add_distrib,expect_const univ_nonempty]
  exact add_le_add (charge_bound k) le_rfl

def loss (S : Suite) (Q : ℕ) (ε : ℝ) := 2 * endpointLoss S Q ε + 4 * readCost S Q

include hq near in
theorem fixed_gap {l : ℕ} (M : SenderGame.OutputSpec S l) :
    |score sid E Y ρ B s k u (data S false) ν - score sid E Y ρ B s k u (data S true) ν| ≤
      loss S Q ε := by
  let m := fun b => 𝔼 T, 𝔼 a, detached sid E Y ρ B T s k u (data S b) a
  have h := middle sid E Y ρ B s k u M hq
  refine (abs_sub_le _ (m false) _).trans ((add_le_add (one_side sid E Y ρ B s k u _ hq near)
    ((abs_sub_le _ (m true) _).trans (add_le_add h (show _ ≤ endpointLoss S Q ε from ?_)))).trans (le_of_eq ?_))
  · rw [abs_sub_comm]
    exact one_side sid E Y ρ B s k u _ hq near
  · unfold loss
    ring

end PublicRun
end QromOT.BatchOT.Grouped.Eight.Suite.Encoding
