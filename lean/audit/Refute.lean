import QromOT.Grouped.Certified
import QromOT.Efficiency.Simulator.Link.Elementary
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1600000
set_option synthInstance.maxSize 4096
namespace QromOT.BatchOT.Grouped.Lattice.FourWay
open Cslib Cslib.Quantum Cslib.Crypto Cslib.Crypto.Protocols.UC Cslib.Crypto.Protocols.UC.Quantum
open Cslib.Crypto.Protocols.UC.Quantum.Computational
open QromOT.BatchOTq QromOT.BatchOT.Grouped.Shape QromOT.BatchOT.Grouped.Shape.Encoding
open FS.Growing FS.Growing.Regev Certified
open OracleComp (QueriesSatisfy)
open scoped Classical

theorem qs_left {J α β : Type} {S : J → Type} {p : ℕ ⊕ J → Prop}
    {X : ProbOracleComp S α} {K : α → ProbOracleComp S β}
    (h : QueriesSatisfy p (X >>= K)) : QueriesSatisfy p X := by
  induction X using ProbOracleComp.induction with
  | pure => exact .pure _
  | sample_bind n k ih =>
    rw [ProbOracleComp.sample_unifFin] at h ⊢
    obtain ⟨hq, hk⟩ := QueriesSatisfy.liftBind_iff.mp h
    exact QueriesSatisfy.liftBind_iff.mpr ⟨hq, fun r => ih r (hk r)⟩
  | query_bind q k ih =>
    obtain ⟨hq, hk⟩ := QueriesSatisfy.liftBind_iff.mp h
    exact QueriesSatisfy.liftBind_iff.mpr ⟨hq, fun r => ih r (hk r)⟩

theorem vector_head {P : Params} {S : Shape P} {α : Type} (m : ℕ) (hm : 0 < m)
    (f : Fin m → S.Code α) : ∃ K, Reads.vector m f = f ⟨0, hm⟩ >>= K := by
  cases m with
  | zero => omega
  | succ m => exact ⟨_, rfl⟩

variable {Sid : Type} [Global.Session Sid] [DecidableEq Sid] (sid : Sid)
variable {AQ AR : ℕ → Type} {LA : (k : ℕ) → ℕ → AQ k → Type}
  (external : Presentation (fun k => LA k k) (fun k => netSpec (AQ k) (AR k)))

theorem width_gt (k : ℕ) :
    3 < (encoding (Sid := Sid) k).address.width + (encoding (Sid := Sid) k).width := by
  have h : (encoding (Sid := Sid) k).address.width = _ := addressCode_width Sid k
  have h4 : BitCode.tagWidth 12 = 4 := by decide
  rw [h, h4]; omega

/-- The stub `honest_certificate` is false as stated. -/
theorem honest_certificate_false (r : (shape 0).Receiver) (s : (shape 0).Sender)
    (h : Nonempty (DepQPTCertificate (fun k C => Quantum.GlobalPort.bindTarget
    ((Certified.real encoding sid setupPort (LA := LA) external partyPort).protocol k) k C)
  (setupPort (Sid := Sid)).words (partyPort.words.sum rawReal.words) (setupPort (Sid := Sid)).lend
  (DepWordInterface.lendSum partyPort.lend rawReal.lend))) : False := by
  obtain ⟨c⟩ := h
  have e := c.elementary 0 ∅ (.inr (.deliver 1)) ({r, s} : (shape 0).Memory)
  obtain ⟨K, hK⟩ := vector_head (S := shape 0) (Fintype.card (shape 0).G)
    (Fintype.card_pos (α := Fin 1))
    (fun i => Reads.firstGroup r ((Fintype.equivFin (shape 0).G).symm i))
  change QueriesSatisfy IsElementaryReq (ProbOracleComp.simulate (Quantum.GlobalPort.component _)
    (ProbOracleComp.simulate ((encoding (Sid := Sid) 0).read sid 1)
      ((Reads.vector _ (fun i => Reads.firstGroup r ((Fintype.equivFin (shape 0).G).symm i)) >>= _) >>= _ >>= _))) at e
  rw [hK] at e
  unfold Reads.firstGroup Reads.fetch Reads.get at e
  simp only [ProbOracleComp.simulate_bind, ProbOracleComp.simulate_query, bind_assoc] at e
  unfold Encoding.read at e
  simp only [ProbOracleComp.simulate_bind, ProbOracleComp.simulate_query, bind_assoc] at e
  have e1 := qs_left e
  simp only [Quantum.GlobalPort.component] at e1
  exact (Nat.not_le_of_gt (width_gt (Sid := Sid) 0))
    (QromOT.BatchOT.Global.CertifiedSimElementary.elementary_arity
      ((QueriesSatisfy.liftBind_iff.mp e1).1))
end QromOT.BatchOT.Grouped.Lattice.FourWay
#print axioms QromOT.BatchOT.Grouped.Lattice.FourWay.honest_certificate_false

#print axioms QromOT.BatchOT.Grouped.Lattice.FourWay.honest_certificate_false
