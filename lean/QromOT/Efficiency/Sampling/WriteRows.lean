import QromOT.Efficiency.Sampling.PatchTime
import QromOT.Efficiency.Honest.Index
import QromOT.Efficiency.Simulator.IndexedWords

/-! # Computing the ordered write lists by row
The row order is the public enumeration of the protocol, independent of
the underlying implementation of finite sets.
-/

noncomputable section
namespace QromOT.BatchOT.Global.CertifiedRows
open Cslib Cslib.Crypto.Protocols.UC Cslib.Crypto.Protocols.UC.Quantum
open QromOT.BatchOTq Compact AuthenticatedLayout CertifiedNetworkPorts CertifiedSetupWords
open Turing.MultiTapeTM ComputableInPolyTime CertifiedFixed
open Cslib.Crypto.Protocols.UC.ProgrammableRO (Writes)
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 800000

variable {P : Params} {Sid : Type} [Session Sid]

abbrev Cell (P : Params) := Σ k : Key P, Value k

def hCell (f : P.Flight1) (z : P.Row → ZMod 2 → P.Pad) (a : ZMod 2) (i : P.Row) :
    Cell P :=
  ⟨⟨.main,(⟨.addrH,(i,a,(f i).1,(f i).2 a)⟩ : P.Addr)⟩,z i a + (f i).2 (a+1)⟩

def fCell (f : P.Flight1) (z : P.Row → ZMod 2 → P.Pad)
    (K : P.Row → ZMod 2 → P.Key) (a : ZMod 2) (i : P.Row) : Cell P :=
  ⟨⟨.main,(⟨.addrF,(i,a,z i a)⟩ : P.Addr)⟩,K i a - (f i).1⟩

private theorem mapSome {α β : Type} (g : α → β) (l : List α) :
    l.filterMap (fun i => some (g i)) = l.map g := by
  induction l <;> simp_all

theorem write_eq (f : P.Flight1) (z : P.Row → ZMod 2 → P.Pad)
    (K : P.Row → ZMod 2 → P.Key) :
    AuthSender.write f z K =
      ((setupRows P).map (hCell f z 0) ++ (setupRows P).map (hCell f z 1)) ++
      ((setupRows P).map (fCell f z K 0) ++ (setupRows P).map (fCell f z K 1)) := by
  let br := (setupRows P).map (fun i => (i,(0 : ZMod 2))) ++
    (setupRows P).map (fun i => (i,(1 : ZMod 2)))
  let asH : List P.Addr := br.map (fun (i,a) => ⟨.addrH,(i,a,(f i).1,(f i).2 a)⟩)
  let asF : List P.Addr := br.map (fun (i,a) => ⟨.addrF,(i,a,z i a)⟩)
  let put : P.Addr → Option (Cell P) := fun x =>
    (firstWrite f z K x).map (fun v => ⟨(⟨.main,x⟩ : Key P),v⟩)
  change (asH ++ asF).filterMap put = _
  simp only [List.filterMap_append,asH,asF,br,List.map_append,List.map_map,
    List.filterMap_map,Function.comp_def,put,firstWrite,ite_true,and_self,
    Option.map_some,mapSome]
  rfl

def atRow (P : Params) [Nonempty P.Row] (j : ℕ) : P.Row :=
  P.rowEnum.symm ⟨if j < Fintype.card P.Row then j else 0,by
    have := Fintype.card_pos (α := P.Row)
    split <;> omega⟩

theorem atRow_eq [Nonempty P.Row] (i : Fin (Fintype.card P.Row)) :
    atRow P i.val = P.rowEnum.symm i := by
  unfold atRow
  congr 1
  exact Fin.ext (ite_eq_left i.isLt)

variable {X : Type} {enc : X ↪ List Bool} {F : X → Params} [∀ x, Nonempty (F x).Row]

theorem encodeRows (sid : Sid) (entries : ∀ x, (F x).Row → Cell (F x))
    (hn : ComputableInPolyTime (fun x => Fintype.card (F x).Row) enc encUnary)
    (hp : ComputableInPolyTime (fun p : X × ℕ =>
      entryEnc (F p.1) sid (entries p.1 (atRow (F p.1) p.2))) (encProd enc encUnary) encBits) :
    ComputableInPolyTime (fun x => encList (entryEnc (F x) sid)
      ((setupRows (F x)).map (entries x))) enc encBits := by
  let f := fun x (j : Fin (Fintype.card (F x).Row)) =>
    entryEnc (F x) sid (entries x ((F x).rowEnum.symm j))
  have hh : ComputableInPolyTime (fun y : X × ℕ =>
      if h : y.2 < Fintype.card (F y.1).Row then f y.1 ⟨y.2,h⟩ else [])
      (encProd enc encUnary) encBits := by
    have htest := unary_lt' (snd enc encUnary) (hn.comp (fst enc encUnary))
    refine (htest.ite hp (const [])).of_enc_eq ?_
    rintro ⟨x,j⟩
    by_cases h : j < Fintype.card (F x).Row
    · simp only [Function.comp_apply,h,decide_true,ite_true,dite_true]
      rw [atRow_eq (P := F x) ⟨j,h⟩]
    · simp [h]
  refine (SimQPT.indexed_words_ppt f hn hh).of_enc_eq fun x => ?_
  rw [encBits_apply,encList_eq_encList_bits_map (entryEnc (F x) sid)]
  simp only [setupRows,List.map_map,Function.comp_def,f]

end QromOT.BatchOT.Global.CertifiedRows
