module

public import QromOT.Security.OracleSimulation.PassiveReads
public import QromOT.Security.Passive.Key.Red

/-!
# Finite oracle access at the passive reduction's first activation

After programming the challenge rows and flight-one cells, the reduction reads the packet,
its digest, the tags, and both pads per output. The program returns just these classical
fields. Attaching the original tables recovers the audited initial state exactly.
-/

@[expose] public section

namespace QromOT.BatchOTq.Compact

open QromOT.BatchOT QromOT.BatchOT.CorruptSender QromOT.BatchOT.Passive
  QromOT.BatchOTq.Passive QromOT.BatchOTq.Receiver.Rows Cslib Cslib.Crypto.Protocols.UC

variable {P : Params}

/-- The passive reduction's transcript, choice correction and two pads per output. -/
structure KeyView (P : Params) where
  view : PassiveView P
  corr : P.Choice
  pads : P.Pairs

def KeyView.state (v : KeyView P) (T : P.Table) (Hb : P.BindTable) : PSt P :=
  PSt.start ⟨T, Hb, v.view.f1, v.view.L, v.view.h, v.view.ρ, v.view.tg, true,
      v.view.ab, v.view.ζ, none⟩ (some v.corr) (some v.pads)

/-- The two output pads per OT for the already derived delta. -/
def padsAt (T : P.Table) (sc : SendCoins P) (ab : P.OutSeed) (Δ : P.L) : P.Pairs :=
  fun j b => T.out sc.ζ j b (lam P.π Δ b (mix (P.outRow ab j) sc.r))

private theorem padsAt_congr {T T' : P.Table} (sc : SendCoins P) (ab : P.OutSeed) (Δ : P.L)
    (h : ∀ x ∈ padAddresses sc ab Δ, T' x = T x) :
    padsAt T' sc ab Δ = padsAt T sc ab Δ := by
  funext j b
  exact h _ (Finset.mem_image_of_mem _ (Finset.mem_univ (j,b)))

/-- The program uses the delta already read with the tags when choosing the pad addresses. -/
noncomputable def readKeyView {W : Type} (dflt : P.Table) (H : RowHiding P)
    (n : FirstNonce P) (b : P.Row → ZMod 2) (sc : SendCoins P)
    (ρ : P.Seed) (ab : P.OutSeed) (tl : P.Row → ZMod 2 → H.Tail) :
    ProbOracleComp (ROPorts P W) (KeyView P) := do
  let f := firstFlight n
  let L ← readEval dflt (packetReads f) (packetReads₂ f)
    (fun T => tailPacket H ∅ T sc f (honestLabels sc) tl)
  let h ← readBind L
  let (tg, Δ) ← readEval dflt (tagReads ρ) (tagReads₂ sc ρ)
    (fun T => (Sender.tags T sc ρ, Sender.delta T sc ρ))
  let O ← readEval dflt (padAddresses sc ab Δ) (fun _ => ∅) (fun T => padsAt T sc ab Δ)
  return ⟨⟨f, L, h, ρ, tg, ab, sc.ζ⟩, labCorr ab (trueLabels sc b Δ), O⟩

/-- The read-built result equals the reduction's own build at every fixed challenge and draw.
The two backend tables in the comparison state are exactly the programmed ones. -/
theorem runFrom_readKeyView {W ι : Type} {I : ι → Type} {M : Machine I (ROPorts P W)}
    (H : RowHiding P) (d : Draws P H) (ch : Lattice.Challenge P)
    (dflt : P.Table) (s : M.State)
    (hr : AnswersReads M ((Key.buildD d ch).table (PCfg.h2 P)) d.Hb s) :
    (fun x : KeyView P × M.State => (x.1.state ((Key.buildD d ch).table (PCfg.h2 P)) d.Hb, x.2))
        <$> M.runFrom (readKeyView dflt H d.n d.b d.sc d.ρ d.ab d.tl) s =
      pure (Key.build H d ch, s) := by
  simp only [readKeyView, Machine.runFrom_bind,
    runFrom_readEval hr _ _ _ _ (fun _ h => packetReads₂_congr _ h)
      (fun _ h₁ h₂ => tailPacket_congr _ _ _ _ _ _ h₁ h₂),
    pure_bind, runFrom_readBind hr,
    runFrom_readEval hr _ _ _ _ (fun _ h => tagReads₂_congr _ _ h)
      (fun _ h₁ h₂ => tags_congr _ _ h₁ h₂),
    runFrom_readEval hr _ _ (fun _ => ∅) _ (fun _ _ => rfl)
      (fun _ h _ => padsAt_congr _ _ _ h), Machine.runFrom_pure, map_pure]
  rfl

end QromOT.BatchOTq.Compact
