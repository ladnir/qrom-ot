import EchoOT.BatchOT.Global.M6SimQPTExplicitReceiver
import EchoOT.BatchOT.Global.M6SimQPTPassiveSparse

/-! # Passive simulator with explicit well-typed defaults -/

noncomputable section
set_option backward.isDefEq.respectTransparency false
namespace EchoOT.BatchOT.Global.M6SimQPTExplicit

open Cslib Cslib.Quantum Cslib.Probability Cslib.Crypto.Protocols.UC Cslib.Crypto.Protocols.UC.Quantum
open EchoOT.BatchOT EchoOT.BatchOTq Compact Receiver.Rows
open ReceiverHonestProgram M6HonestQPTSparse
open FixedTables Programmable SessionRouting ReceiverPhysicalTrigger

variable {P : Params}

def passiveView (d : Defaults P) (H : RowHiding P) (c : PassiveCoins H) :
    Code P (Compact.PassiveView P) := do
  let f := firstFlight c.n
  let l ← readValue d.table (packetReads f) (packetReads₂ f) (PassiveView.packet H c)
  let h ← binding l
  let k ← first f
  let y ← get .challenge (code (FS.Digests P) (k,h))
  let ρ := (decode P.Seed y).getD d.seed
  let tg ← readValue d.table (zeroTagReads c.sc.η ρ) (fun _ => ∅) (fun t => passiveTags t c.sc.η ρ c.W)
  return ⟨f,l,h,ρ,tg,c.ab,c.sc.ζ⟩

def passiveSchedule (d : Defaults P) (H : RowHiding P) (q : ReceiverRuntime.Schedule P)
    (mem : PassiveRuntime.Memory H) :
    ProbOracleComp (PassiveRuntime.Actions P) (Option (FS.Message P) × PassiveRuntime.Memory H) := do
  let s : PassiveRuntime.Active P ← match mem with
    | .fresh c => do
      let v ← ProbOracleComp.simulate PassiveRuntime.viewAction (passiveView d H c)
      pure {v := v}
    | .active s => pure s
  let (y,t) ← PassiveRuntime.advance q s
  return (y,.active t)

variable [Nonempty P.Seed] [Nonempty P.Table]

theorem passiveSchedule_chosen (H : RowHiding P) (q : ReceiverRuntime.Schedule P)
    (mem : PassiveRuntime.Memory H) :
    passiveSchedule chosenDefaults H q mem = PassiveRuntime.step H q mem := by
  cases mem <;> rfl

variable {Sid : Type} [DecidableEq Sid]

omit [Nonempty P.Seed] [Nonempty P.Table] in
theorem passiveView_eval (sid : Sid) (g : State P Sid) (d : Defaults P) (H : RowHiding P)
    (c : PassiveCoins H) :
    ProbOracleComp.runWith (algebraic sid) (passiveView d H c) g =
      PMF.pure (PassiveView.view H c (g.tables sid)
        ((g.tables sid).challenge (PassiveView.address H c (g.tables sid))),g) := by
  let f := firstFlight c.n
  have hp := readValue_eval sid g d.table (packetReads f) (packetReads₂ f) (PassiveView.packet H c)
    (fun _ h₁ => packetReads₂_congr f h₁)
    (fun _ h₁ h₂ => tailPacket_congr _ _ _ _ _ _ h₁ h₂)
  have ht (ρ : P.Seed) := readValue_eval sid g d.table (zeroTagReads c.sc.η ρ) (fun _ => ∅)
    (fun U => passiveTags U c.sc.η ρ c.W) (fun _ _ => rfl) (by
      intro U h _
      have hc : U.checkExp ρ = (g.tables sid).main.checkExp ρ :=
        h _ (Finset.mem_union_left _ (Finset.mem_singleton_self _))
      have hb : ∀ j : P.Check, U.bit c.sc.η ρ j 0 0 = (g.tables sid).main.bit c.sc.η ρ j 0 0 :=
        fun j => h _ (Finset.mem_union_right _ (Finset.mem_image_of_mem _ (Finset.mem_univ j)))
      simp only [passiveTags,hc,hb])
  simp only [passiveView, f] at hp ⊢
  simp only [binding,first,ReceiverHonestProgram.get,ProbOracleComp.runWith_bind,
    ProbOracleComp.runWith_query,ProbOracleComp.runWith_pure,hp,ht,algebraic,PMF.pure_bind,
    ReceiverBasisRead.portAnswer_first_decode,ReceiverBasisRead.portAnswer_challenge_decode,
    ReceiverBasisRead.portAnswer_bind_decode,Option.getD_some,PassiveView.address,PassiveView.view]

end EchoOT.BatchOT.Global.M6SimQPTExplicit
