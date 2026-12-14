import EchoOT.BatchOT.Global.M6NetworkPorts
import CslibFrontier.Computability.Probabilistic.Oracle.Combinators

/-! # Typed-to-word composition for simulator activation stages -/

noncomputable section
set_option backward.isDefEq.respectTransparency false
namespace EchoOT.BatchOT.Global.M6SimQPT

open Cslib Cslib.Probability Cslib.Crypto.Protocols.UC.Quantum
open Turing.MultiTapeTM ComputableInPolyTime
open M6NetworkPorts

variable {α Op : Type} [DecidableEq Op]
  {Y Z : α → Type} (i : α ↪ List Bool)

structure WordStage (code : (a : α) → BitCode (Y a)) (source : (a : α) → FunctionOracleComp Op (Y a)) where
  run : α → FunctionOracleComp Op (List Bool)
  ppt : IsOraclePPTOn i encBits run
  exact : ∀ a, run a = word (code a) <$> source a

namespace WordStage

variable {i} {cy : (a : α) → BitCode (Y a)} {cz : (a : α) → BitCode (Z a)}
  {f : (a : α) → FunctionOracleComp Op (Y a)}

def ofEq (r : WordStage i cy f) {g : (a : α) → FunctionOracleComp Op (Y a)}
    (h : ∀ a, f a = g a) : WordStage i cy g where
  run := r.run
  ppt := r.ppt
  exact a := (r.exact a).trans (congrArg (fun p => word (cy a) <$> p) (h a))

def pureWord [Finite Op] (x : (a : α) → Y a)
    (hx : ComputableInPolyTime (fun a => word (cy a) (x a)) i encBits) :
    WordStage (Op := Op) i cy (fun a => pure (x a)) where
  run a := pure (word (cy a) (x a))
  ppt := hx.isOraclePPTOn
  exact _ := (map_pure _ _).symm

/-- Every raw word receives a bounded implementation, while exactness need
only be proved on canonical internal values. The preceding stage supplies
canonical words even after arbitrary oracle replies. -/
def bind (r : WordStage i cy f) (next : (a : α) → Y a → FunctionOracleComp Op (Z a))
    (raw : α × List Bool → FunctionOracleComp Op (List Bool))
    (hraw : IsOraclePPTOn (encProd i encBits) encBits raw)
    (hex : ∀ a y, raw (a,word (cy a) y) = word (cz a) <$> next a y) :
    WordStage i cz (fun a => f a >>= next a) where
  run a := r.run a >>= fun w => raw (a,w)
  ppt := r.ppt.bind_with hraw
  exact a := by
    rw [r.exact,bind_map_left,map_bind]
    exact bind_congr (hex a)

def map (r : WordStage i cy f) (g : (a : α) → Y a → Z a)
    (raw : α × List Bool → List Bool)
    (hraw : ComputableInPolyTime raw (encProd i encBits) encBits)
    (hex : ∀ a y, raw (a,word (cy a) y) = word (cz a) (g a y)) :
    WordStage i cz (fun a => g a <$> f a) where
  run a := (fun w => raw (a,w)) <$> r.run a
  ppt := r.ppt.map_with (f := fun a w => raw (a,w)) hraw
  exact a := by
    rw [r.exact,Functor.map_map,Functor.map_map]
    exact congrArg (fun m => m <$> f a) (funext (hex a))

end WordStage

end EchoOT.BatchOT.Global.M6SimQPT
