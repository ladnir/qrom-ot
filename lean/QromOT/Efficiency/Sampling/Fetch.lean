import Batteries.Tactic.OpenPrivate
import QromOT.Efficiency.Sampling.PrivateReady
import QromOT.Efficiency.Reduction.Codec.WarmNative

/-! # The four prefix deliveries need just one general warm transition

A receiver outside the initial phase cannot emit flight one. Even in that
case we retain the exact state distribution of its first delivery. When
flight one is emitted, the remaining three steps have no random draws.
-/

noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2000000
namespace QromOT.BatchOT.Global.CertifiedPrivate
open Cslib Cslib.Probability QromOT.BatchOTq QromOT.BatchOT.FS QromOT.BatchOTq.Passive
open QromOT.BatchOTq.Compact.PassiveReduction CertifiedFixedCodec CertifiedFixed
open private innerDeliver from QromOT.Efficiency.Reduction.HonestMachine

variable {P : Params} {H : Receiver.Rows.RowHiding P}

def hasPrefix (s : Warm P) : Bool :=
  match s.rph, s.sph with
  | .start, .wait1 => true
  | _,_ => false

def nextPrefix (hit : Bool) (s : Warm P) : Option (PassiveExchange.Prefix P) × Warm P :=
  if hit then
    let resp : P.Flight4 := (s.view.L,s.view.tg)
    (some ⟨s.view.f1,s.view.h,s.view.ρ,resp⟩,
      {s with rph := .wait4, sph := .wait5, rout := some (.f3 s.view.ρ), sout := some (.f4 resp)})
  else (none,s)

variable [Nonempty P.Table] (base : FixedTables.Tables P) (ch : CorruptSender.Lattice.Challenge P)

theorem deliver_ready (i : Fin 2) (s : State H) :
    let p := readyValue H base.main base.bind ch s
    (innerDeliver H base ch i).run s =
      (fun r => (r.1,Sum.inr (p.1,r.2))) <$> warmNet (.deliver i) p.2 := by
  dsimp only
  exact innerDeliver_warm base ch i _ _

def packNext (hit : Bool) (H : Receiver.Rows.RowHiding P) (w : Writes P) (r : NetR P × Warm P) :
    Option (PassiveExchange.Prefix P) × State H :=
  let t := nextPrefix hit r.2
  (t.1,.inr (w,t.2))

theorem fetch_ready (s : State H) :
    let p := readyValue H base.main base.bind ch s
    (PassiveExchange.fetch (innerDeliver H base ch)).run s =
      packNext (hasPrefix p.2) H p.1 <$> warmNet (.deliver 1) p.2 := by
  dsimp only
  unfold PassiveExchange.fetch
  rw [StateT.run_bind,deliver_ready,bind_map_left]
  generalize readyValue H base.main base.bind ch s = q
  rcases q with ⟨w,⟨view,cr,pad,σ,m,rph,sph,ro,so⟩⟩
  cases rph with
  | start =>
    cases sph <;> simp only [warmNet, show (1 : Fin 2) ≠ 0 by decide,ite_false,pure_bind,map_pure,packNext,nextPrefix,hasPrefix,
      StateT.run_bind,innerDeliver_warm,warmSend,warmRecv,ite_true] <;> rfl
  | _ =>
    cases so with
    | none => rfl
    | some f =>
      cases f <;> cases σ <;> cases m <;> try rfl
      all_goals simp only [warmNet,show (1 : Fin 2) ≠ 0 by decide,ite_false,warmRecv,bind_assoc,pure_bind,
        map_bind,map_pure,packNext,nextPrefix,hasPrefix]
      all_goals rfl

end QromOT.BatchOT.Global.CertifiedPrivate
