import QromOT.Efficiency.Sampling.BaseReader

/-! # Ordinary packet, tags and output pads in the passive test

The initial branch uses neither the hiding tails nor the secret-key coins.
The challenge fixes only the setup and selected keys. The packet digest is
read from the original bind table.
-/

noncomputable section
namespace QromOT.BatchOT.Global.CertifiedFixed

open QromOT.BatchOT QromOT.BatchOT.CorruptSender QromOT.BatchOT.Passive
open QromOT.BatchOTq QromOT.BatchOTq.Passive QromOT.BatchOTq.Receiver.Rows
open QromOT.BatchOTq.Compact QromOT.BatchOTq.Compact.PassiveReduction
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1300000

variable {P : Params} {H : RowHiding P}

def prepareView (T : P.Table) (Hb : P.BindTable) (c : Coins H) : KeyView P :=
  let f := firstFlight c.n
  let L := Sender.packet T c.sc f
  let Δ := Sender.delta T c.sc c.ρ
  ⟨⟨f,L,Hb L,c.ρ,Sender.tags T c.sc c.ρ,c.ab,c.sc.ζ⟩,
    labCorr c.ab (trueLabels c.sc c.b Δ),padsAt T c.sc c.ab Δ⟩

theorem initialView_eq (T : P.Table) (Hb : P.BindTable) (c : Coins H)
    (ch : Lattice.Challenge P) :
    readyValue H T Hb ch (.inl c) =
      let w : Writes P := ⟨c.n,c.b,c.K,ch⟩
      (w,Warm.start (prepareView (fun x => (w.main x).getD (T x)) Hb c)) := by
  let d := c.attach T Hb
  let t := (Key.buildD d ch).table (PCfg.h2 P)
  let f := firstFlight c.n
  let Δ := Sender.delta t c.sc c.ρ
  let view (p : P.Packet) : KeyView P :=
    ⟨⟨f,p,Hb p,c.ρ,Sender.tags t c.sc c.ρ,c.ab,c.sc.ζ⟩,
      labCorr c.ab (trueLabels c.sc c.b Δ),padsAt t c.sc c.ab Δ⟩
  change ((⟨c.n,c.b,c.K,ch⟩ : Writes P),Warm.start
    (view (tailPacket H ∅ t c.sc f (honestLabels c.sc) c.tl))) = _
  rw [tailPacket_empty]
  change ((⟨c.n,c.b,c.K,ch⟩ : Writes P),Warm.start (prepareView ((Key.buildD d ch).table (PCfg.h2 P)) Hb c)) = _
  rw [passiveBuild_table]
  rfl

end QromOT.BatchOT.Global.CertifiedFixed
