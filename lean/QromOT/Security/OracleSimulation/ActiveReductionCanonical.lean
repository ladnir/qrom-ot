module

public import QromOT.Security.OracleSimulation.ActiveReductionReads
public import QromOT.Security.Sender.Inv.Steps

/-! # A common classical state for the active compact and eager reductions

The comparison state retains the eager reduction's audit records. Projecting to the
compact controller drops those records and both main tables. -/

@[expose] public section

namespace QromOT.BatchOTq.Compact.ActiveReduction

open QromOT.BatchOT QromOT.BatchOT.CorruptSender QromOT.BatchOTq.Sender Cslib Cslib.Crypto.Protocols.UC

variable {P : Params}

structure Data (P : Params) where
  c : Coins P
  T : P.Table
  v : P.Table
  B : P.BindTable
  ch : Lattice.Challenge P

/-- The fields of the old core that can change. -/
structure Live (P : Params) where
  σ : Option P.Choice
  phase : RPhase P
  out : Option (Flight P)
  sout : Option (Flight P)
  cut : Option (P.Flight2 × Option P.Packet)
  dec : Option (P.Flight4 × BitVec P.wb)
  mark : Bool
  flag₁ : Bool
  flag₂ : Bool
  refreshed : Bool

def Live.start : Live P := ⟨none, .start, none, none, none, none, false, false, false, false⟩

def Live.warm (d : Data P) (s : Live P) : Warm P :=
  ⟨d.ch, ⟨d.c.recv, s.σ, s.phase, s.out⟩, s.sout, s.refreshed⟩

def Live.core (d : Data P) (s : Live P) : Core P :=
  { T := effective d.c (s.warm d) d.T d.v
    prog := false
    vS := if s.refreshed then .off else .eager d.v
    n := d.c.n
    b := some d.c.b
    k := d.c.k
    K := some (fun i => (d.ch i).2)
    ρ := d.c.ρ
    ab := some d.c.ab
    σ := s.σ
    phase := s.phase
    out := s.out
    sOut := s.sout
    cut := s.cut
    dec := s.dec
    mark := s.mark
    flag₁ := s.flag₁
    flag₂ := s.flag₂
    fin := none }

def liveOf (r : Bool) (k : Core P) : Live P :=
  ⟨k.σ, k.phase, k.out, k.sOut, k.cut, k.dec, k.mark, k.flag₁, k.flag₂, r⟩

theorem core_start (d : Data P) : (Live.start.core d, d.B) =
    Key.build (d.c.attach d.T d.v d.B) d.ch := by
  have h := activeBuild_table (d.c.attach d.T d.v d.B) d.ch
  apply Prod.ext
  swap
  · rfl
  change { (Key.build (d.c.attach d.T d.v d.B) d.ch).1 with
    T := fun x => (activeWrite d.c.n d.c.b d.c.k d.ch x).getD (d.T x) } = _
  erw [← h]

def spent (s : Live P) (m : Flight P) :=
  match s.phase, m with
  | .wait2, .f2 _ => true
  | _, _ => s.refreshed

private theorem refresh_table (d : Data P) (s : Live P) (k : Core P) :
    ((liveOf true k).core d).T =
      refreshT d.c.ρ (s.core d).T (if s.refreshed then none else some d.v) := by
  funext a
  cases hr : s.refreshed <;>
    simp [Live.core, effective, Warm.slice, Live.warm, liveOf, refreshT, Params.seedSlice, hr]
  by_cases ha : Params.seedOf a = some d.c.ρ <;> simp [Finset.piecewise, ha, effective, Warm.slice]

/-- Raw deterministic outcome of the audited receiver on the initialized slots. -/
noncomputable def raw (d : Data P) (s : Live P) (m : Flight P) : NetR P × Core P :=
  let k := s.core d
  match s.phase, m with
  | .wait2, .f2 h =>
    (some (.f3 d.c.ρ), Inv.front3Post k h none (if s.refreshed then none else some d.v))
  | .wait4 h, .f4 f => match s.σ with
    | some σ => honestDecide (Inv.decCore k h f (d.B f.1) d.c.b d.c.ab)
        d.c.recv false h f σ (d.B f.1)
    | none => (none, k)
  | .wait6 lab, .f6 f => match s.σ with
    | some σ => flight6Core k lab σ f
    | none => (none, k)
  | _, _ => (none, k)

noncomputable def receive (d : Data P) (s : Live P) (m : Flight P) : NetR P × Live P :=
  let x := raw d s m
  (x.1, liveOf (spent s m) x.2)

theorem raw_law [Nonempty P.Table] [Nonempty P.OutSeed] (cfg : SimConfig P)
    (d : Data P) (s : Live P) (m : Flight P) :
    recvStep cfg HybCfg.h2.knobs (s.core d) m (tableAns d.B (recvCall (s.core d) m)) =
      pure (raw d s m) := by
  have hp : (s.core d).phase = s.phase := rfl
  have hs : (s.core d).σ = s.σ := rfl
  cases h : s.phase <;> cases m <;>
    simp only [recvCall, recvStep, hp, hs, raw, h, tableAns]
  case wait2.f2 h =>
    cases hr : s.refreshed <;> simp only [Inv.front3_eq, Live.core, hr, Bool.false_eq_true,
      ite_false, ite_true, drawSlice, pure_bind]
  case wait4.f4 h f =>
    cases s.σ <;> rfl
  case wait6.f6 => cases s.σ <;> rfl

theorem receive_core (d : Data P) (s : Live P) (m : Flight P) :
    ((receive d s m).2).core d = (raw d s m).2 := by
  cases h : s.phase <;> cases m <;> simp only [receive, raw, spent, h] <;> try rfl
  case wait2.f2 h =>
    have ht := refresh_table d s (Inv.front3Post (s.core d) h none (if s.refreshed then none else some d.v))
    let k := Inv.front3Post (s.core d) h none (if s.refreshed then none else some d.v)
    change (liveOf true k).core d = k
    calc
      _ = { (liveOf true k).core d with T := k.T } := by
        have he : ((liveOf true k).core d).T = k.T := ht
        rw [← he]
      _ = k := rfl
  case wait4.f4 _ f =>
    cases hσ : s.σ with
    | none => rfl
    | some σ =>
      obtain ⟨ph, o, he, _⟩ := Inv.honestDecide_snd
        (Inv.decCore (s.core d) _ f (d.B f.1) d.c.b d.c.ab) d.c.recv false _ f σ (d.B f.1)
      rw [he]
      rfl
  case wait6.f6 _ f =>
    cases hσ : s.σ with
    | none => rfl
    | some σ =>
      first
      | rename_i lab
        rcases Inv.flight6Core_snd (s.core d) lab σ f with he | ⟨o,he⟩ <;> rw [he] <;> rfl

/-- Casting a deterministic receive result back to the original state gives the audited
receiver's entire state, including its cut, opening, and flags. -/
theorem receive_eager [Nonempty P.Table] [Nonempty P.OutSeed] (cfg : SimConfig P)
    (d : Data P) (s : Live P) (m : Flight P) :
    recvStep cfg HybCfg.h2.knobs (s.core d) m (tableAns d.B (recvCall (s.core d) m)) =
      pure ((receive d s m).1, (receive d s m).2.core d) := by
  rw [raw_law, receive_core]
  rfl

theorem receive_sout (d : Data P) (s : Live P) (m : Flight P) : (receive d s m).2.sout = s.sout := by
  cases hp : s.phase <;> cases m <;> simp only [receive, raw, hp, liveOf] <;> try rfl
  case wait4.f4 _ f =>
    cases hs : s.σ with
    | none => rfl
    | some σ =>
      obtain ⟨ph, o, he, _⟩ := Inv.honestDecide_snd
        (Inv.decCore (s.core d) _ f (d.B f.1) d.c.b d.c.ab) d.c.recv false _ f σ (d.B f.1)
      rw [he]
      rfl
  case wait6.f6 _ f =>
    cases hs : s.σ with
    | none => rfl
    | some σ =>
      rename_i lab
      rcases Inv.flight6Core_snd (s.core d) lab σ f with he | ⟨o,he⟩ <;> rw [he] <;> rfl

private theorem eq_of_pure {α : Type} {x y : α} (h : (pure x : ProbComp α) = pure y) : x = y := by
  apply Inv.mem_support_pure' (spec := unifSpec)
  rw [← h]
  rfl

theorem receive_visible [Nonempty P.Table] [Nonempty P.OutSeed] (cfg : SimConfig P)
    (d : Data P) (s : Live P) (m : Flight P) :
    receiverOn (s.core d).T d.B (s.warm d).recv m =
      ((receive d s m).1, ((receive d s m).2.warm d).recv) := by
  by_cases hp : s.phase = .wait2
  · cases m <;> simp only [receiverOn, Live.warm, receive, raw, hp, liveOf] <;> try rfl
    all_goals simp [Live.core, hp]
  · have h := recv_visible cfg (s.core d) d.c.b d.c.ab m d.B rfl rfl rfl
        (fun he => False.elim (hp he))
    rw [receive_eager, map_pure] at h
    exact (eq_of_pure h).symm

def party (d : Data P) (s : Live P) (i : Fin 2) (x : BatchInput P) :
    Option (OTOutput P.Output) × Live P :=
  if i = 0 then (none, s) else
    let r := inputCore x (s.core d)
    (r.1, liveOf s.refreshed r.2)

theorem party_core (d : Data P) (s : Live P) (i : Fin 2) (x : BatchInput P) :
    ((party d s i x).1, (party d s i x).2.core d) =
      (if i = 0 then (none,s.core d) else inputCore x (s.core d)) := by
  by_cases hi : i = 0 <;> cases x <;> cases h : s.σ <;> simp [party, inputCore, hi, Live.core, h, liveOf,
    Live.warm]
  rfl

theorem party_warm (d : Data P) (s : Live P) (i : Fin 2) (x : BatchInput P) :
    ((party d s i x).1, (party d s i x).2.warm d) =
      (if i = 0 then (none,s.warm d) else
        let r := receiverInput x (s.warm d).recv
        (r.1, {s.warm d with recv := r.2})) := by
  by_cases hi : i = 0 <;> cases x <;> cases h : s.σ <;>
    simp [party, inputCore, receiverInput, hi, Live.core, h, liveOf, Live.warm] <;> cases s.phase <;> rfl

noncomputable def network (d : Data P) (s : Live P) : NetQ P → NetR P × Live P
  | .deliver i => if i = 1 then match s.phase with
      | .start => let f := some (.f1 (firstFlight d.c.n))
                  (f, {s with phase := .wait2, out := f})
      | _ => match s.sout with
        | some m => receive d s m
        | none => (none, s)
    else (none,s)
  | .read i => (if i = 0 then s.sout else s.out, s)
  | .inject i m => if i = 0 then receive d {s with sout := some m} m else (none,s)
  | .ro _ => (none,s)

theorem network_core [Nonempty P.Table] [Nonempty P.OutSeed] (cfg : SimConfig P)
    (d : Data P) (s : Live P) (q : NetQ P) :
    netStepC cfg HybCfg.h2.knobs (s.core d) q (tableAns d.B (netCall (s.core d) q)) =
      pure ((network d s q).1, (network d s q).2.core d) := by
  have hph : (s.core d).phase = s.phase := rfl
  have hso : (s.core d).sOut = s.sout := rfl
  cases q with
  | read | ro => rfl
  | inject i m =>
    by_cases hi : i = 0
    · simp only [netStepC, netCall, network, ite_eq_left hi]
      exact receive_eager cfg d {s with sout := some m} m
    · simp only [netStepC, network, ite_eq_right hi]
  | deliver i =>
    by_cases hi : i = 1
    · cases hp : s.phase <;> cases ho : s.sout <;>
        simp only [netStepC, netCall, network, ite_eq_left hi, hph, hso, hp, ho] <;>
        first | (rw [← ho]; rfl) | apply receive_eager
    · simp only [netStepC, network, ite_eq_right hi]

end QromOT.BatchOTq.Compact.ActiveReduction
