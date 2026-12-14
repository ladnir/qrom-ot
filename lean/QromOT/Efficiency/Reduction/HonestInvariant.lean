import QromOT.Efficiency.Reduction.HonestSupport
import QromOT.Efficiency.Reduction.HonestNarrow

namespace QromOT.BatchOT.Global.CertifiedFixed
open Cslib Cslib.Quantum Cslib.Crypto.Protocols.UC Cslib.Crypto.Protocols.UC.Quantum
open QromOT.BatchOTq QromOT.BatchOT.FS QromOT.BatchOTq.Compact
open QromOT.BatchOTq.Compact.PassiveReduction QromOT.BatchOTq.Receiver.Rows
open AuthReceiverReplay AuthReceiverReplayCaller

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1600000

variable {P : Params} [Nonempty P.Table] {H : RowHiding P}

def honestGood (s : HonestPublicState H) : Prop := s.2.isSome → isWarm s.1

theorem honestLegacyStep_preserves (base : FixedTables.Tables P)
    (ch : CorruptSender.Lattice.Challenge P) (j : LegacyCommand P) (s : HonestPublicState H)
    (hs : honestGood s) (y : LegacyR P j × HonestPublicState H)
    (hy : y ∈ (honestLegacyStep H base ch j s).support) : honestGood y.2 := by
  rcases j with ⟨i,a⟩ | q
  · obtain ⟨st,front⟩ := s
    rw [honestLegacyStep, honestLocalStep, PMF.support_pure] at hy
    rcases Set.mem_singleton_iff.mp hy with rfl
    exact fun _ => ⟨_,rfl⟩
  · obtain ⟨st,front⟩ := s
    rw [honestLegacyStep, honestLocalStep, PMF.support_map] at hy
    obtain ⟨r,hr,rfl⟩ := hy
    rw [PMF.mem_support_bind_iff] at hr
    obtain ⟨⟨v,st'⟩,hp,hr⟩ := hr
    rw [PMF.support_map] at hr
    obtain ⟨x,hx,rfl⟩ := hr
    have h : (st',some v) ∈ (honestPreparation H base ch (st,front)).support := by
      rw [honestPreparation, PMF.support_map]
      exact ⟨(v,st'),hp,rfl⟩
    have hw := (honestPreparation_warm base ch (st,front) hs _ h).1
    exact fun _ => scheduleHonest_warm base ch q v st' hw x hx

variable {Sid W Ref : Type} [Session Sid] [Wires W] [Fintype Ref] [DecidableEq Ref]

/-- The prepared raw handler preserves the relation needed to interpret each
subsequent wide query, including calls before any honest input. -/
theorem honestPreparing_preserves (sid : Sid) (base : FixedTables.Tables P)
    (foreign : Sid → FixedTables.Tables P) [DecidableEq Sid]
    (ch : CorruptSender.Lattice.Challenge P) (κ : ℕ)
    (q : _) (x : Runtime W Ref (HonestPublicState H)) (hx : honestGood x.1)
    (v : Ports P Sid W (LegacyL P κ) (LegacyR P) q) (x' : Runtime W Ref (HonestPublicState H))
    (hm : (v,x') ∈ (preparingHandler (L := LegacyL P κ) (honestPreparation H base ch)
      (honestLegacyRaw H sid base foreign ch) (honestLegacyStep H base ch) q x).support) :
    honestGood x'.1 := by
  obtain ⟨s,d⟩ := x
  rcases q with op | ⟨j | ⟨⟩,e⟩
  · rw [preparingHandler, oldHandler, PMF.support_map] at hm
    rcases hm with ⟨⟨a,d'⟩,_,hm⟩
    cases hm
    exact hx
  · rw [preparingHandler, oldHandler, PMF.support_map] at hm
    rcases hm with ⟨⟨a,s'⟩,ha,hm⟩
    cases hm
    exact honestLegacyStep_preserves base ch j s hx _ ha
  · rw [preparingHandler, PMF.mem_support_bind_iff] at hm
    obtain ⟨r,hr,hm⟩ := hm
    rw [oldHandler, PMF.support_pure] at hm
    have he := Set.mem_singleton_iff.mp hm
    cases he
    exact fun _ => (honestPreparation_warm base ch s hx r hr).1

end QromOT.BatchOT.Global.CertifiedFixed
