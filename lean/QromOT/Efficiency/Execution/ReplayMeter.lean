import QromOT.Efficiency.Execution.ReplayEval

/-! # Metering the hosted foreign replay execution -/

noncomputable section
set_option backward.isDefEq.respectTransparency false

namespace QromOT.BatchOT.Global.CertifiedReplay

open Cslib Cslib.Quantum Cslib.Crypto.Protocols.UC Cslib.Crypto.Protocols.UC.Quantum
open QromOT.BatchOTq AuthenticatedLayout AuthReceiverReplay Programmable
open OracleComp (IsCostBounded)

variable {P : Params} {Sid J W : Type} [Session Sid] [DecidableEq Sid] {L R : J → Type}

private def hostCharge (cap : ℕ) (q : QOp W ⊕ (Σ j : Command P Sid J,
    Sum.elim L (Cslib.Crypto.Protocols.UC.GlobalPort.Stamped
      (Cslib.Crypto.Protocols.UC.ProgrammableRO.Position Sid 2) (SetupL P Sid 0)) j ↪ W)) : ℕ :=
  match q with
  | .inl _ => 0
  | .inr ⟨j,_⟩ => scanAllowance P Sid cap j

/-- A passive meter adding the scan allowance before each actual classical
activation. It forwards the original body and never influences a reply. -/
def metered (t : Sid) (W : Type) :=
  show Machine (Ports P Sid (W ⊕ Scratch P Sid) L R) (WidePorts P Sid W L R) from
  let M := (machine (L := L) (R := R) t).host W
  { State := Cache P Sid × ℕ
    init := M.init.map (fun d => (d, 0))
    handle := fun q (d,w) =>
      (fun (a,d') => (a,d',w + hostCharge (P := P) d.length q)) <$> (M.handle q).run d }

/-- The entire activation program, including callbacks and device operations,
is unchanged after erasing the ghost meter. -/
theorem runFrom_eraseMeter {α : Type} (t : Sid) (Y : ProbOracleComp (WidePorts P Sid W L R) α)
    (d : Cache P Sid) (w : ℕ) :
    ((machine (L := L) (R := R) t).host W).runFrom Y d =
      (fun (a,d',_) => (a,d')) <$> (metered (L := L) (R := R) t W).runFrom Y (d,w) := by
  refine Machine.runFrom_map_state ((machine (L := L) (R := R) t).host W)
    (metered t W) Prod.fst ?_ Y (d,w)
  intro q s
  rcases s with ⟨d,w⟩
  simp only [metered, StateT.run, Functor.map_map]
  exact (id_map _).symm


/-- Both ledgers bound the actual metered execution. Every stamped command
pays the cache scan, even when it has zero entries or is rejected. -/
theorem runFrom_meter_bound {α : Type} (t : Sid)
    (Y : ProbOracleComp (WidePorts P Sid W L R) α) {Qw N cap : ℕ}
    (hW : IsCostBounded (portCost (entries (P := P))) Y Qw)
    (hN : IsCostBounded (portCost (fun _ => 1)) Y N)
    (d : Cache P Sid) (w : ℕ) (hc : d.length + Qw ≤ cap)
    (x : α × Cache P Sid × ℕ)
    (hx : x ∈ OracleComp.support ((metered (L := L) (R := R) t W).runFrom Y (d,w))) :
    x.2.1.length ≤ d.length + Qw ∧
      x.2.2 ≤ w + N * scanBase P Sid cap + 2 * (1 + A P Sid + B P) * Qw := by
  let M := metered (P := P) (L := L) (R := R) t W
  change x ∈ OracleComp.support (M.runFrom Y (d,w)) at hx
  induction hW generalizing d w N with
  | pure a n =>
    have he : x = (a,d,w) := by simpa using hx
    subst x
    change d.length ≤ d.length + n ∧ w ≤ _
    constructor <;> omega
  | liftBind q cont n hcont ih =>
    obtain ⟨hNm, hNext⟩ := (IsCostBounded.liftBind_iff).mp hN
    erw [Machine.runFrom_bind, OracleComp.mem_supportWith_bind_iff] at hx
    obtain ⟨⟨a,d',w'⟩, ha, hx⟩ := hx
    have hQ := IsCostBounded.query (spec := probOracleSpec (WidePorts P Sid W L R))
      (cost := portCost (entries (P := P))) q
    have ha' : (a,d') ∈ OracleComp.support
        (((machine (L := L) (R := R) t).host W).runFrom (OracleComp.query q) d) := by
      rw [runFrom_eraseMeter t _ _ w, OracleComp.mem_supportWith_map_iff]
      exact ⟨(a,d',w'),ha,rfl⟩
    have hg := runFrom_length t _ hQ d (a,d') ha'
    change d'.length ≤ d.length + portCost (entries (P := P)) q at hg
    have hdn : d'.length + n ≤ cap := by omega
    have htail := ih a (by simpa using hNext a) d' w' hdn hx
    have hs : w' ≤ w + portCost (fun _ => 1) q * scanBase P Sid cap +
        2 * (1 + A P Sid + B P) * portCost (entries (P := P)) q := by
      rw [Machine.runFrom_call] at ha
      rcases q with k | (op | ⟨j,e⟩)
      · change _ ∈ OracleComp.support
          ((fun a => (a,d,w)) <$> ProbOracleComp.sample (ProbComp.unifFin k)) at ha
        obtain ⟨_,_,he⟩ := OracleComp.mem_supportWith_map_iff.mp ha
        cases he
        exact Nat.le_add_right _ _
      · change _ ∈ OracleComp.support
          ((fun (a,d') => (a,d',w)) <$>
            (((machine (L := L) (R := R) t).host W).handle (.inl op)).run d) at ha
        obtain ⟨_,_,he⟩ := OracleComp.mem_supportWith_map_iff.mp ha
        cases he
        exact Nat.le_add_right _ _
      · change _ ∈ OracleComp.support
          ((fun (a,d') => (a,d',w + scanAllowance P Sid d.length j)) <$>
            (((machine (L := L) (R := R) t).host W).handle (.inr ⟨j,e⟩)).run d) at ha
        obtain ⟨_,_,he⟩ := OracleComp.mem_supportWith_map_iff.mp ha
        cases he
        have h := scanAllowance_le j (show d.length ≤ cap by omega)
        change w + scanAllowance P Sid d.length j ≤ w + 1 * scanBase P Sid cap +
          2 * (1 + A P Sid + B P) * entries j
        omega
    constructor
    · omega
    · have hNmT : portCost (fun _ => 1) q + (N - portCost (fun _ => 1) q) ≤ N := by omega
      have hn := Nat.mul_le_mul_right (scanBase P Sid cap) hNmT
      rw [Nat.add_mul] at hn
      rw [Nat.mul_add]
      omega


/-- Every path of the uninstrumented host admits the bounded scan meter. -/
theorem runFrom_scan_budget {α : Type} (t : Sid)
    (Y : ProbOracleComp (WidePorts P Sid W L R) α) {Qw N : ℕ}
    (hW : IsCostBounded (portCost (entries (P := P))) Y Qw)
    (hN : IsCostBounded (portCost (fun _ => 1)) Y N)
    (d : Cache P Sid) (a : α) (d' : Cache P Sid)
    (h : (a,d') ∈ OracleComp.support (((machine (L := L) (R := R) t).host W).runFrom Y d)) :
    ∃ w, (a,d',w) ∈ OracleComp.support ((metered (L := L) (R := R) t W).runFrom Y (d,0)) ∧
      d'.length ≤ d.length + Qw ∧
      w ≤ N * scanBase P Sid (d.length + Qw) + 2 * (1 + A P Sid + B P) * Qw := by
  rw [runFrom_eraseMeter t Y d 0, OracleComp.mem_supportWith_map_iff] at h
  obtain ⟨⟨a₀,d₀,w⟩, hw, he⟩ := h
  cases he
  have hb := runFrom_meter_bound t Y hW hN d 0 le_rfl (a,d',w) hw
  exact ⟨w,hw, by simpa only [Nat.zero_add] using hb⟩

end QromOT.BatchOT.Global.CertifiedReplay
