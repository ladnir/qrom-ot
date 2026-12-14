import EchoOT.BatchOT.Global.PassiveInit
import EchoOT.BatchOT.Global.PassiveFlat
import EchoOT.BatchOT.Global.ReceiverLocalPorts

/-! # Passive local FS adapter at every external schedule position -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
namespace EchoOT.BatchOT.Global.PassiveLocal
open Cslib Cslib.Quantum Cslib.Crypto.Protocols.UC Cslib.Crypto.Protocols.UC.Quantum
open EchoOT.BatchOT EchoOT.BatchOTq Compact FixedTables Programmable FS FS.ReceiverExchange
open EchoOT.BatchOTq.Passive Receiver.Rows SimP
open PassiveRuntime (Phase Active)
open ReceiverRuntime (Schedule)
variable {P : Params}

def prefixOf (v : Compact.PassiveView P) : PassiveExchange.Prefix P := ⟨v.f1,v.h,v.ρ,v.L,v.tg⟩
def effective (T : Tables P) (v : Compact.PassiveView P) : Tables P :=
  {T with challenge := Function.update T.challenge (T.first v.f1,v.h) v.ρ}

def simState (T : Tables P) (v : Compact.PassiveView P) (p : Option (Phase P)) : SimSt P :=
  let view := v.withTables T.main T.bind
  match p with
  | none => SimSt.start view
  | some ph =>
    let s : SimSt P := ⟨view,none,none,.wait4,.wait5,some (.f3 v.ρ),some (.f4 (v.L,v.tg))⟩
    match ph with
    | .keys | .response | .correction => s
    | .payload u => {s with u := some u,rph := .wait6,rout := some (.f5 (v.ab,u))}
    | .finish u Y =>
      {s with u := some u,rph := .wait6,rout := some (.f5 (v.ab,u)),y := some (u,Y),sph := .done,sout := some (.f6 (v.ζ,Y))}
    | .done u Y =>
      {s with u := some u,rph := .done,rout := some (.f5 (v.ab,u)),y := some (u,Y),sph := .done,sout := some (.f6 (v.ζ,Y))}

def cache (T : Tables P) (v : Compact.PassiveView P) : Option (Phase P) → PassiveExchange.Cache P
  | none => .fresh ⟨T.first,T.challenge⟩
  | some ph =>
    let a : Active P := ⟨v,ph⟩
    let h := PassiveExchange.conditioned T.first T.challenge (prefixOf v)
    let stage := match ph with | .keys => .keys | .response => .response | _ => .rest
    .ready ⟨h,some (prefixOf v),stage,a.fromSender,a.fromReceiver⟩

def represent (T : Tables P) (v : Compact.PassiveView P) (p : Option (Phase P)) (f : BatchState P) :=
  (cache T v p,simState T v p,f)

def activate (p : Option (Phase P)) := some (p.getD .keys)

def query : Schedule P → FS.Query P
  | .deliver i => .deliver i
  | .inject i m => .inject i m
  | .read i => .read i

def rawReg := Empty ⊕ (Empty ⊕ Empty)
instance : IsEmpty rawReg := inferInstanceAs (IsEmpty (Empty ⊕ (Empty ⊕ Empty)))
def wires (h : HashPort) : Fin (h.inputBits P + h.outputBits P) ↪ rawReg ⊕ FS.lend P (h.command P) := by
  cases h <;> exact Function.Embedding.inr


end EchoOT.BatchOT.Global.PassiveLocal
