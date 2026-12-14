import QromOT.Efficiency.Simulator.WordStage

/-! # Exact compiled simulator branches after normalizing oracle replies -/

noncomputable section
set_option backward.isDefEq.respectTransparency false
namespace QromOT.BatchOT.Global.SimQPT.WordStage

open Cslib Cslib.Probability Cslib.Crypto.Protocols.UC.Quantum
open Turing.MultiTapeTM
open CertifiedNetworkPorts

variable {α Op : Type} [DecidableEq Op] [Finite Op] {i : α ↪ List Bool}
  {Y : α → Type} {code : (a : α) → BitCode (Y a)}

def ite (test : α → Bool) (hp : ComputableInPolyTime test i encBool)
    {f g : (a : α) → FunctionOracleComp Op (Y a)}
    (r : WordStage i code f) (s : WordStage i code g) :
    WordStage i code (fun a => if test a then f a else g a) where
  run a := if test a then r.run a else s.run a
  ppt := IsOraclePPTOn.ite hp r.ppt s.ppt
  exact a := by
    cases h : test a
    · simpa only [h,Bool.false_eq_true,ite_false] using s.exact a
    · simpa only [h,ite_true] using r.exact a

def discard {Z : α → Type} {cz : (a : α) → BitCode (Z a)}
    {f : (a : α) → FunctionOracleComp Op (Y a)} {g : (a : α) → FunctionOracleComp Op (Z a)}
    (r : WordStage i code f) (s : WordStage i cz g) :
    WordStage i cz (fun a => f a >>= fun _ => g a) where
  run a := r.run a >>= fun _ => s.run a
  ppt := r.ppt.seq s.ppt
  exact a := by
    rw [r.exact,s.exact,bind_map_left,map_bind]

end QromOT.BatchOT.Global.SimQPT.WordStage
