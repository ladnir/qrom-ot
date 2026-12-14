module

public import QromOT.Security.OracleSimulation.ActiveReduction
public import QromOT.Security.OracleSimulation.KeyDecision

/-! # The active reduction's eager receiver state projected to the compact controller -/

@[expose] public section

namespace QromOT.BatchOTq.Compact.ActiveReduction

open QromOT.BatchOT QromOT.BatchOT.CorruptSender QromOT.BatchOTq.Sender Cslib

variable {P : Params}

def Coins.attach (c : Coins P) (T v : P.Table) (B : P.BindTable) : Key.Pre P :=
  ⟨B, T, v, c.n, c.b, c.k, c.ρ, c.ab⟩

theorem initR_eq [Nonempty P.Table] [Nonempty P.Seed] [Nonempty P.OutSeed]
    (keyS : ProbComp P.KeyCoins) :
    Key.initR P keyS = (do
      let B ← ProbComp.uniform P.BindTable
      let T ← ProbComp.uniform P.Table
      let v ← ProbComp.uniform P.Table
      let c ← coins keyS
      pure (Key.RState.pending (c.attach T v B))) := by
  simp only [Key.initR, coins, bind_assoc, pure_bind, Coins.attach]

/-- Only these receiver fields determine party outputs and the next flight. -/
def visible (rc : RecvCoins P) (c : Core P) : QromOT.BatchOTq.RState P :=
  ⟨rc, c.σ, c.phase, c.out⟩

def visibleReply (rc : RecvCoins P) (r : NetR P × Core P) : NetR P × QromOT.BatchOTq.RState P :=
  (r.1, visible rc r.2)

theorem start_visible (c : Coins P) (T v : P.Table) (B : P.BindTable) (ch : Lattice.Challenge P) :
    visible c.recv (Key.build (c.attach T v B) ch).1 = (Warm.start c ch).recv := rfl

theorem input_visible (rc : RecvCoins P) (x : BatchInput P) (c : Core P) :
    ((inputCore x c).1, visible rc (inputCore x c).2) = receiverInput x (visible rc c) := by
  cases x <;> cases h : c.σ <;> simp only [inputCore, receiverInput, visible, h] <;>
    rfl

theorem front3_visible [Nonempty P.Table] (c : Core P) (v : P.Table) (b : P.Row → ZMod 2)
    (ab : P.OutSeed) (hv : c.vS = .eager v) (hph : c.phase = .wait2)
    (h : P.Flight2) (Hb : P.BindTable) :
    visibleReply (c.sc b ab).recv <$> front3 c h none =
      pure (receiverOn c.T Hb (visible (c.sc b ab).recv c) (.f2 h)) := by
  simp only [front3, hv, drawSlice, pure_bind, map_pure, visibleReply, visible, receiverOn,
    hph, Receiver.flight3, Core.sc, SimCoins.recv, Option.map_some]

/-- At flight four the original decision, including its proof-only flags, yields exactly the
same receiver output and next phase as the finite-read honest receiver. -/
theorem decision_visible [Nonempty P.OutSeed] (cfg : SimConfig P) (c : Core P) (b : P.Row → ZMod 2)
    (ab : P.OutSeed) (h : P.Flight2) (f : P.Flight4) (σ : P.Choice) (Hb : P.BindTable)
    (hb : c.b = some b) (ha : c.ab = some ab) (hph : c.phase = .wait4 h) (hs : c.σ = some σ) :
    visibleReply (c.sc b ab).recv <$> decision cfg HybCfg.h2.knobs c h f σ (Hb f.1) =
      pure (receiverOn c.T Hb (visible (c.sc b ab).recv c) (.f4 f)) := by
  simp only [decision, hb, ha, drawOpt, pure_bind, HybCfg.h2, HybCfg.knobs,
    honestDecide, Prog.honestState_false_eq, map_pure, visibleReply, visible, receiverOn,
    hph, hs]
  cases hacc : Receiver.onFlight4 c.T Hb (c.sc b ab).recv (some h) (some f) with
  | none => rfl
  | some lab =>
    cases Receiver.flight5 (c.sc b ab).recv σ (some lab) <;> rfl

theorem output_visible (c : Core P) (b : P.Row → ZMod 2) (ab : P.OutSeed)
    (lab : P.Row → P.L) (σ : P.Choice) (f : P.Flight6) (Hb : P.BindTable)
    (hb : c.b = some b) (ha : c.ab = some ab) (hf : c.fin = none)
    (hph : c.phase = .wait6 lab) (hs : c.σ = some σ) :
    visibleReply (c.sc b ab).recv (flight6Core c lab σ f) =
      receiverOn c.T Hb (visible (c.sc b ab).recv c) (.f6 f) := by
  simp only [flight6Core, hf, hb, ha, visibleReply, visible, receiverOn, hph, hs]
  cases Receiver.output c.T (c.sc b ab).recv σ (some lab) (some f) <;> simp only [hs, hph]

/-- Any injected or replayed flight, including a malformed or premature one, has the same
public reply and receiver state under the original reduction's table and the honest receiver.
The refresh hypothesis is required only while waiting for flight two. -/
theorem recv_visible [Nonempty P.Table] [Nonempty P.OutSeed] (cfg : SimConfig P)
    (c : Core P) (b : P.Row → ZMod 2) (ab : P.OutSeed) (m : Flight P) (Hb : P.BindTable)
    (hb : c.b = some b) (ha : c.ab = some ab) (hf : c.fin = none)
    (hv : c.phase = .wait2 → ∃ v, c.vS = .eager v) :
    visibleReply (c.sc b ab).recv <$> recvStep cfg HybCfg.h2.knobs c m (tableAns Hb (recvCall c m)) =
      pure (receiverOn c.T Hb (visible (c.sc b ab).recv c) m) := by
  cases hp : c.phase <;> cases m <;>
    simp only [recvCall, recvStep, hp, visible, receiverOn, tableAns, map_pure] <;> try (solve | simp only [visibleReply, visible, hp])
  case wait2.f2 h =>
    obtain ⟨v, he⟩ := hv hp
    simpa only [receiverOn, visible, hp] using front3_visible c v b ab he hp h Hb
  case wait4.f4 h f =>
    cases hs : c.σ with
    | none => simp [hs, visibleReply, visible, hp]
    | some σ =>
      simpa only [receiverOn, visible, hp, hs, tableAns] using decision_visible cfg c b ab h f σ Hb hb ha hp hs
  case wait6.f6 lab f =>
    cases hs : c.σ with
    | none => simp [hs, visibleReply, visible, hp]
    | some σ =>
      simp only [map_pure]
      apply congrArg pure
      simpa only [receiverOn, visible, hp, hs] using output_visible c b ab lab σ f Hb hb ha hf hp hs


end QromOT.BatchOTq.Compact.ActiveReduction
