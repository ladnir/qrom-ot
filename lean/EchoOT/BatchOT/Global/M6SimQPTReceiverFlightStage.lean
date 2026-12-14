import EchoOT.BatchOT.Global.M6SimQPTExplicitReceiverWords
import EchoOT.BatchOT.Global.M6SimQPTSparseStage

/-! # Assemble both adaptive reads and final packet for the receiver response -/

noncomputable section
set_option backward.isDefEq.respectTransparency false
namespace EchoOT.BatchOT.Global.M6SimQPT

open Cslib Cslib.Quantum Cslib.Probability Cslib.Crypto.Protocols.UC.Quantum
open EchoOT.BatchOT EchoOT.BatchOTq Compact Receiver.Glue Receiver.HiddenSpike
open M6HonestQPTSparse M6HonestQPTOrder M6NetworkPorts
open Turing.MultiTapeTM ComputableInPolyTime

variable {X Ch : Type} [DecidableEq Ch] {i : X ↪ List Bool} {P : X → Params}
  [∀ x, Nonempty (P x).Offset]
  (d : (a : X) → (P a).Table) (enc : (a : X) → ProbComp (P a).EncCoins)
  (mem : (a : X) → ReceiverCore.Memory (P a)) (K : (a : X) → (P a).Flight1)
  (seed : (a : X) → (P a).Seed) (o : (a : X) → (P a).Check → ZMod 2)

def f4first (a : X) : List (P a).Addr :=
  readOrder (packetReads (K a) ∪ tagReads (seed a))

def f4second (a : X) (t : List (Entry (P a))) : List (P a).Addr :=
  let T := table (d a) t
  readOrder (packetReads₂ (K a) T ∪ receiverTagCells (mem a).r (mem a).η (seed a) T)

def f4finish (a : X) (t : List (Entry (P a))) : (P a).Flight4 :=
  let T := table (d a) t
  ((rowsPart (P a) (enc a)).pkt T (mem a).r (mem a).η (mem a).ξ (K a) (seed a),
    tagsO (mem a).r (mem a).η T (o a) (seed a))

def f4Source
    (read : (a : X) → (x : (P a).Addr) → FunctionOracleComp (DeviceOperation ⊕ Ch) ((P a).Val x))
    (a : X) : FunctionOracleComp (DeviceOperation ⊕ Ch) ((P a).Flight4) := do
  let t ← readTape (read a) (f4first K seed a) []
  let u ← readTape (read a) (f4second d mem K seed a t) t
  pure (f4finish d enc mem K seed o a u)

def receiverFlightStage (code : (a : X) → BitCode ((P a).Flight4))
    (read : (a : X) → (x : (P a).Addr) → FunctionOracleComp (DeviceOperation ⊕ Ch) ((P a).Val x))
    (primitive : X → List Bool → List (List Bool) → FunctionOracleComp (DeviceOperation ⊕ Ch) (List Bool))
    (hread : ∀ a x (t : List (Entry (P a))), primitive a (addrWord x) (t.map entryWord) =
      (fun y => entryWord ⟨x,y⟩) <$> read a x)
    (hp : IsOraclePPTOn (encProd i (encProd encBits (encList encBits))) encBits
      (fun x : X × List Bool × List (List Bool) => primitive x.1 x.2.1 x.2.2))
    (hw : ComputableInPolyTime (fun a => bits (P a).Addr + (P a).w) i encUnary)
    (hlen : ∀ a x t y, y ∈ OracleComp.support (primitive a x t) → y.length = bits (P a).Addr + (P a).w)
    (ha : ComputableInPolyTime (fun a => (f4first K seed a).map addrWord) i (encList encBits))
    (next : X × List (List Bool) → List (List Bool))
    (hn : ComputableInPolyTime next (encProd i (encList encBits)) (encList encBits))
    (hnEq : ∀ a t, next (a,t.map entryWord) = (f4second d mem K seed a t).map addrWord)
    (finish : X × List (List Bool) → List Bool)
    (hf : ComputableInPolyTime finish (encProd i (encList encBits)) encBits)
    (hfEq : ∀ a t, finish (a,t.map entryWord) = word (code a) (f4finish d enc mem K seed o a t)) :
    WordStage i code (f4Source d enc mem K seed o read) := by
  let first := sparseStage (fun a => (f4first K seed a).map addrWord) (fun _ => []) primitive
  let prim2 (p : X × List (List Bool)) := primitive p.1
  let second := sparseStage next Prod.snd prim2
  have pFirst := sparseStage_ppt (fun a => (f4first K seed a).map addrWord) (fun _ => []) primitive
    ha (const []) hp hw hlen
  have pPrim2 : IsOraclePPTOn
      (encProd (encProd i (encList encBits)) (encProd encBits (encList encBits))) encBits
      (fun x : (X × List (List Bool)) × List Bool × List (List Bool) => prim2 x.1 x.2.1 x.2.2) :=
    hp.preprocess (prepare := fun x : (X × List (List Bool)) × List Bool × List (List Bool) => (x.1.1,x.2)) (by fun_prop)
  have pSecond := sparseStage_ppt (P := fun x : X × List (List Bool) => P x.1)
    next Prod.snd prim2 hn (ComputableInPolyTime.snd _ _) pPrim2 (hw.comp (ComputableInPolyTime.fst _ _))
    (fun a x t y hy => hlen a.1 x t y hy)
  let secondOutput (x : X × List (List Bool)) := (fun u => finish (x.1,u)) <$> second x
  have prepOut : ComputableInPolyTime (fun x : (X × List (List Bool)) × List (List Bool) => (x.1.1,x.2))
      (encProd (encProd i (encList encBits)) (encList encBits)) (encProd i (encList encBits)) := by fun_prop
  have pSecondOutput : IsOraclePPTOn (encProd i (encList encBits)) encBits secondOutput :=
    pSecond.map_with (f := fun x y => finish (x.1,y))
      (hf.comp prepOut)
  exact {
    run a := first a >>= fun t => secondOutput (a,t)
    ppt := pFirst.bind_with pSecondOutput
    exact a := by
      have hFirst := sparseStage_exact (f4first K seed) (fun _ => []) read primitive hread a
      rw [show first a = List.map entryWord <$> readTape (read a) (f4first K seed a) [] from hFirst,
        bind_map_left]
      unfold f4Source
      simp only [map_bind]
      apply bind_congr
      intro t
      unfold secondOutput second
      have he : sparseStage next Prod.snd prim2 (a,t.map entryWord) =
          sparseStage (fun _ : Unit => (f4second d mem K seed a t).map addrWord)
            (fun _ => t.map entryWord) (fun _ => primitive a) () := by
        unfold sparseStage
        rw [hnEq]
        rfl
      rw [he]
      have hu : sparseStage (fun _ : Unit => (f4second d mem K seed a t).map addrWord)
          (fun _ => t.map entryWord) (fun _ => primitive a) () =
          List.map entryWord <$> readTape (read a) (f4second d mem K seed a t) t :=
        sparseStage_exact (fun _ : Unit => f4second d mem K seed a t) (fun _ => t)
          (fun _ => read a) (fun _ => primitive a) (fun _ => hread a) ()
      change ((fun u => finish (a,u)) <$> sparseStage
        (fun _ : Unit => (f4second d mem K seed a t).map addrWord)
        (fun _ => t.map entryWord) (fun _ => primitive a) ()) = _
      rw [hu,Functor.map_map,map_eq_pure_bind]
      simp only [map_pure]
      apply bind_congr
      intro u
      rw [hfEq]
  }

end EchoOT.BatchOT.Global.M6SimQPT
