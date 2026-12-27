import QromOT.Grouped.EightPadDraw
import QromOT.Grouped.SaltedEight

/-! # The joint pad comparison for the actual stopped receiver -/

noncomputable section
namespace QromOT.BatchOT.Grouped.Eight.Suite.Encoding.Transcript.MaskGame
open Cslib Cslib.Quantum Cslib.Crypto.Protocols.UC Cslib.Crypto.Protocols.UC.Quantum
open Cslib.Crypto.Protocols.UC.Quantum.ProgrammableRO (State)
open QromOT.BatchOT.Global.AuthenticatedAbsorb
open QromOT.BatchOT.Grouped.Eight.Ring Protocol
open Cslib.Probability.PMF Finset
open scoped BigOperators Classical
local notation "𝒰" => Cslib.Probability.PMF.uniformOfFintype
set_option synthInstance.maxSize 3000
set_option maxHeartbeats 1800000

variable {S : Suite}
namespace Stop

variable {Sid W Ref : Type} [DecidableEq Sid] (E : S.Encoding Sid) (sid : Sid)

variable (T : S.Book) (t : Split.Local S) (order : Order S)
    (p : Pending E W)

def caller (x : View8 S) : MaskBridge.Test S.G Digit Index Seed E.address.width E.width W :=
  fun m l =>
    let L := buildPacket t x m
    let f := atKey (S := S) (responses T t p.key (L,l))
    route E (leftover E sid t.s.ξ T L t.h x.1) (action f) (p.next f) p.log p.state

theorem caller_cost {Q : ℕ} (hq : Bounded E Q (.inr p))
    (x : View8 S) (m : Array8 S) (l : Lookup S) :
    OracleComp.IsCostBounded (portCost (fun _ : PadSwap.Query E.address.width E.width => 1))
      (caller E sid T t p x m l) Q :=
  route_cost E _ _ _ _ _ (hq _)

def game :=
  Eight.stage order S.parity (jointDraw T p.key) (dec E sid t.s.ξ) (enc E t.s.ξ)
    (fun _ => t.s.difference) (fun _ => γ T t p.key) (caller E sid T t p)

variable [Wires W] [Fintype Ref] [DecidableEq Ref] (ψ : Device W Ref)

theorem game_eq (sim : Bool) (y : Fresh S) (r : S.G → Coins) :
    SaltQuery.score (relabelState (Equiv.sumEmpty W Empty).symm ψ)
      ((game E sid T t order p).respond id S.π sim y r) =
    measured T t order y r E sid p ψ sim := by
  unfold game
  rw [Eight.respond_eq]
  let o := obs T t p.key order y r sim
  let f := atKey (S := S) (responses T t p.key o)
  cases sim <;> exact route_score E sid _ (action f) _ _ _ _ (agree E sid t.s.ξ T o.1 t.h order y)
    ψ (p.next f) p.log p.state

def charge (law : PMF Coins) (T : S.Book) (k : S.KeysMsg) (order : Order S) (Q : ℕ) :=
  2 * ((∑ i : S.G, ∑ j : Other, average (𝒰 (Kept Shifts S.G))
    (fun u => GroupLaw.error (law.map (Eight.sample order S.parity (jointDraw T k) u i)) j)) +
    Q * 2 / √(Fintype.card Seed))

theorem pointwise (simCoins : PMF Coins)
    (ho : S.π t.s.difference = 1) {Q : ℕ} (hq : Bounded E Q (.inr p)) :
    let μ := pi (α := fun _ : S.G => Coins) (fun _ => simCoins)
    |test E sid (draw μ) (actualScene t T false) p ψ -
      test E sid (draw μ) (actualScene t T true) p ψ| ≤ charge simCoins T p.key order Q := by
  intro μ
  rw [test_eq T t order _ _ _ _ false, test_eq T t order _ _ _ _ true]
  simp_rw [← game_eq]
  have h := Eight.bound order S.parity (jointDraw T p.key) (dec E sid t.s.ξ) (enc E t.s.ξ)
    (fun _ => t.s.difference) (fun _ => γ T t p.key) (caller E sid T t p)
    S.π (fun _ => simCoins) (relabelState (Equiv.sumEmpty W Empty).symm ψ)
    (by intro x; rw [map_add,ho,γ,even,add_zero]) (caller_cost E sid T t p hq)
  dsimp only at h
  unfold game μ charge
  dsimp only [SaltedMasks.Stage.cost,SaltedMasks.Stage.law] at h
  rw [Subsingleton.elim (fun a b : S.G => Classical.propDecidable (a = b)) S.groupDec] at h
  exact h

theorem sampled (S : Suite) (a : ProbComp Coins) :
    sampleCoins S a = pi (α := fun _ : S.G => Coins) (fun _ => a.eval) := by
  ext r
  rw [sampleCoins,QromOT.BatchOTq.Receiver.Rows.samplePi_eval,pi_apply]

end Stop
end QromOT.BatchOT.Grouped.Eight.Suite.Encoding.Transcript.MaskGame
