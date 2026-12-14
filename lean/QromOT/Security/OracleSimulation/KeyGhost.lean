module

public import QromOT.Security.Sender.Key.Ghost
public import QromOT.Security.OracleSimulation.KeyRefresh

/-!
# Erasing the whole-table tests in the sender key reduction

The oracle-table predicates used to mark the intermediate games appear in the audited core.
On the h2 path its raw choice is already present and the initial programming is complete.
After erasure, flight three and the honest decision can omit those predicates entirely.
-/

@[expose] public section

namespace QromOT.BatchOTq.Compact

open QromOT.BatchOT QromOT.BatchOT.CorruptSender QromOT.BatchOTq.Sender
  QromOT.BatchOTq.Sender.Key Cslib

variable {P : Params}

def refreshWithoutFlags (c : Core P) (v : P.Table) (h : P.Flight2) (e : Option P.Packet) :
    NetR P × Core P :=
  (some (.f3 c.ρ), { c with
    T := refreshT c.ρ c.T (some v)
    vS := .off
    cut := some (h, e)
    phase := .wait4 h
    out := some (.f3 c.ρ) })

theorem erased_front3 [Nonempty P.Table] (c : Core P) (v : P.Table) (b : P.Row → ZMod 2)
    (hv : c.vS = .eager v) (hp : c.prog = false) (hb : c.b = some b)
    (h : P.Flight2) (e : Option P.Packet) :
    eraseR <$> front3 c h e = pure (eraseR (refreshWithoutFlags c v h e)) := by
  simp only [front3, hv, drawSlice, pure_bind, map_pure, refreshWithoutFlags, eraseR, eraseCore,
    hp, hb]

def decideWithoutFlags (c : Core P) (b : P.Row → ZMod 2) (ab : P.OutSeed)
    (h : P.Flight2) (f : P.Flight4) (σ : P.Choice) (y : BitVec P.wb) :
    NetR P × Core P :=
  honestDecide { c with
    b := some b
    ab := some ab
    dec := some (f, y)
    mark := c.mark || decide (y = h ∧ c.eS ≠ some f.1)} (c.sc b ab).recv false h f σ y

theorem erased_decision [Nonempty P.OutSeed] (cfg : SimConfig P) (c : Core P)
    (b : P.Row → ZMod 2) (ab : P.OutSeed) (hp : c.prog = false)
    (hb : c.b = some b) (ha : c.ab = some ab) (h : P.Flight2)
    (f : P.Flight4) (σ : P.Choice) (y : BitVec P.wb) :
    eraseR <$> decision cfg ⟨.honest, false⟩ c h f σ y =
      pure (eraseR (decideWithoutFlags c b ab h f σ y)) := by
  simp only [decision, hb, ha, drawOpt, pure_bind, map_pure, decideWithoutFlags]
  apply congrArg pure
  apply honestDecide_erase <;> first | rfl | (intros; simp only [eraseCore, hp])

end QromOT.BatchOTq.Compact
