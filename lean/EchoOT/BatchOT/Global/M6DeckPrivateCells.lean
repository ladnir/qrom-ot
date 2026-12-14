import EchoOT.BatchOT.Global.M6DeckPrivateTime
import EchoOT.BatchOT.Global.M6HonestQPTSenderPacketPPT
import EchoOT.BatchOT.Global.M6HonestQPTSenderTagPPT
import EchoOT.BatchOT.Global.M6HonestQPTPayloadSendPPT

/-! # Reusing the honest sparse read algorithms with an encoded challenge

Each key is already a globally routed address. Concatenating it with the
full result of the private evaluator produces the entry format consumed by
the honest packet and tag computations.
-/

noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1600000
namespace EchoOT.BatchOT.Global.M6Private
open Cslib Cslib.Crypto.Protocols.UC.Quantum Turing.MultiTapeTM ComputableInPolyTime
open EchoOT.BatchOTq AuthenticatedLayout SessionRouting Compact
open M6HonestQPTSparse M6HonestQPTRecord

variable {P : Params} {Sid : Type} [Session Sid]

def cells (t : P.Table) (ls : List P.Addr) : List (Entry P) :=
  ls.map fun a => ⟨a,t a⟩

theorem get_cells (t fallback : P.Table) (ls : List P.Addr) :
    ∀ a ∈ ls, table fallback (cells t ls) a = t a := by
  induction ls with
  | nil => simp
  | cons x xs ih =>
    intro a ha
    rw [show cells t (x :: xs) = ⟨x,t x⟩ :: cells t xs from rfl,table]
    by_cases h : a = x
    · subst a; simp
    · rw [Function.update_of_ne h]
      exact ih a ((List.mem_cons.mp ha).resolve_left h)

def twice (t : P.Table) (S : Finset P.Addr) (B : P.Table → Finset P.Addr) :=
  cells t (readOrder S ++ readOrder (B t))

theorem onFirst (t fallback : P.Table) (S : Finset P.Addr) :
    ∀ a ∈ S, table fallback (cells t (readOrder S)) a = t a := by
  intro a ha
  exact get_cells _ _ _ a ((readOrder_perm S).mem_iff.mpr (Finset.mem_toList.mpr ha))

theorem onBoth (t fallback : P.Table) (S : Finset P.Addr) (B : P.Table → Finset P.Addr) :
    let t' := table fallback (twice t S B)
    (∀ a ∈ S, t' a = t a) ∧ (∀ a ∈ B t, t' a = t a) := by
  have h := get_cells t fallback (readOrder S ++ readOrder (B t))
  simp only [List.mem_append,(readOrder_perm _).mem_iff,Finset.mem_toList] at h
  exact ⟨fun a ha => h a (.inl ha), fun a ha => h a (.inr ha)⟩

variable {X : Type} {enc : X ↪ List Bool} {F : ℕ → Params} {k : X → ℕ}
  {eval : X → List Bool → List Bool} {tab : ∀ x, Sid → FixedTables.Tables (F (k x))}

structure Reader (sid : Sid) (enc : X ↪ List Bool) (k : X → ℕ)
    (tab : ∀ x, Sid → FixedTables.Tables (F (k x))) where
  run : X → List Bool → List Bool
  ppt : ComputableInPolyTime (Function.uncurry run) (encProd enc encBits) encBits
  exactEval : ∀ x (a : Key (F (k x))), run x (List.ofFn (encodeAddress sid a)) =
    List.ofFn (encodeAnswer (Sid := Sid) a (readTables (tab x) (sid,a)))

variable {sid : Sid}

theorem Reader.gather (r : Reader sid enc k tab) (ls : ∀ x, List (F (k x)).Addr)
    (h : ComputableInPolyTime (fun x => (ls x).map (keyWord sid)) enc (encList encBits)) :
    ComputableInPolyTime (fun x => (cells (tab x sid).main (ls x)).map (entry sid))
      enc (encList encBits) := by
  have hg := mapWithInput h (f := fun x key => key ++ r.run x key)
    (bitsAppend (snd enc encBits) r.ppt)
  refine hg.of_enc_eq ?_
  intro x
  simp only [cells,List.map_map,Function.comp_def]
  apply congrArg (encList encBits)
  apply List.map_congr_left
  intro a _
  unfold keyWord
  rw [r.exactEval]
  change List.ofFn (Fin.append (encodeAddress sid ⟨.main,a⟩)
    (encodeAnswer (Sid := Sid) ⟨.main,a⟩ ((tab x sid).main a))) = _
  rw [List.ofFn_fin_append]
  rfl

end EchoOT.BatchOT.Global.M6Private
