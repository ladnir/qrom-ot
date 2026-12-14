import EchoOT.BatchOT.Global.M6SimQPTIndexedWords

/-! # Exact totalized main-read entry encoding with a supplied table default -/

noncomputable section
namespace EchoOT.BatchOT.Global.M6SimQPT

open Cslib Cslib.Quantum Cslib.Probability
open EchoOT.BatchOTq Compact M6HonestQPTOrder M6HonestQPTSparse
open Turing.MultiTapeTM ComputableInPolyTime

variable {P : Params}

def mainWord (x : P.Addr) (v : P.Val x) : List Bool :=
  List.ofFn (mainEnc P x v)

def entryWord (e : Entry P) : List Bool :=
  addrWord e.1 ++ mainWord e.1 e.2

open Classical in
def mainValid (x : P.Addr) (w : List Bool) : Bool :=
  decide (w ∈ Set.range (mainWord x))

def normalizeMain (d : P.Table) (x : P.Addr) (w : List Bool) : List Bool :=
  if mainValid x w then w else mainWord x (d x)

theorem normalizeMain_eq (d : P.Table) (x : P.Addr) (y : Fin P.w → Bool) :
    normalizeMain d x (List.ofFn y) =
      mainWord x ((Function.partialInv (mainEnc P x) y).getD (d x)) := by
  classical
  by_cases he : ∃ v, mainEnc P x v = y
  · obtain ⟨v,rfl⟩ := he
    have hm : mainValid x (List.ofFn (mainEnc P x v)) = true := by
      exact decide_eq_true ⟨v,rfl⟩
    simp [normalizeMain,hm,Function.partialInv_left (mainEnc P x).injective,mainWord]
  · have hm : mainValid x (List.ofFn y) = false := by
      apply decide_eq_false
      rintro ⟨v,hv⟩
      exact he ⟨v,List.ofFn_injective hv⟩
    have hi : Function.partialInv (mainEnc P x) y = none := by
      unfold Function.partialInv
      simp [he]
    simp [normalizeMain,hm,hi]

theorem entryWord_eq (d : P.Table) (x : P.Addr) (y : Fin P.w → Bool) :
    entryWord ⟨x,(Function.partialInv (mainEnc P x) y).getD (d x)⟩ =
      addrWord x ++ normalizeMain d x (List.ofFn y) := by
  rw [normalizeMain_eq]
  rfl

/-- Totalized entry assembly uses a uniform field validator and a uniformly
encoded explicit fallback value at the requested address. -/
theorem entry_word_ppt {α : Type} {i : α ↪ List Bool} {F : α → Params}
    (d : (a : α) → (F a).Table) (x : (a : α) → (F a).Addr) {read : α → List Bool}
    (hx : ComputableInPolyTime (fun a => addrWord (x a)) i encBits)
    (hr : ComputableInPolyTime read i encBits)
    (hv : ComputableInPolyTime (fun a => mainValid (x a) (read a)) i encBool)
    (hd : ComputableInPolyTime (fun a => mainWord (x a) (d a (x a))) i encBits) :
    ComputableInPolyTime (fun a => addrWord (x a) ++ normalizeMain (d a) (x a) (read a)) i encBits :=
  bitsAppend hx (ComputableInPolyTime.ite hv hr hd)

theorem normalizeMain_length (d : P.Table) (x : P.Addr) (w : List Bool) :
    (normalizeMain d x w).length = P.w := by
  classical
  cases h : mainValid x w with
  | false => simp [normalizeMain,h,mainWord]
  | true =>
    change decide (w ∈ Set.range (mainWord x)) = true at h
    rcases of_decide_eq_true h with ⟨v,rfl⟩
    simp [normalizeMain, mainValid, mainWord]

/-- Irrespective of the raw reply, a single step returns one exact-width
entry. This is the growth bound used by the sparse transcript loop. -/
theorem entry_word_length (d : P.Table) (x : P.Addr) (w : List Bool) :
    (addrWord x ++ normalizeMain d x w).length = bits P.Addr + P.w := by
  simp [addrWord,normalizeMain_length]

theorem entry_after_read_ppt {α Ch : Type} [DecidableEq Ch] [Finite Ch] {i : α ↪ List Bool}
    {F : α → Params} (d : (a : α) → (F a).Table) (x : (a : α) → (F a).Addr)
    {probe : α → FunctionOracleComp (DeviceOperation ⊕ Ch) (List Bool)}
    (hprobe : IsOraclePPTOn i encBits probe)
    (hx : ComputableInPolyTime (fun a => addrWord (x a)) i encBits)
    (hv : ComputableInPolyTime (fun q : α × List Bool => mainValid (x q.1) q.2)
      (encProd i encBits) encBool)
    (hd : ComputableInPolyTime (fun a => mainWord (x a) (d a (x a))) i encBits) :
    IsOraclePPTOn i encBits (fun a => (fun w => addrWord (x a) ++ normalizeMain (d a) (x a) w) <$> probe a) :=
  hprobe.map_with (f := fun a w => addrWord (x a) ++ normalizeMain (d a) (x a) w)
    (entry_word_ppt (fun q : α × List Bool => d q.1) (fun q => x q.1)
      (hx.comp (fst i encBits)) (snd i encBits) hv (hd.comp (fst i encBits)))

theorem entry_after_read_support {α Ch : Type} {F : α → Params}
    (d : (a : α) → (F a).Table) (x : (a : α) → (F a).Addr)
    (probe : α → FunctionOracleComp (DeviceOperation ⊕ Ch) (List Bool))
    (a : α) (v : List Bool)
    (hv : v ∈ OracleComp.support ((fun w => addrWord (x a) ++ normalizeMain (d a) (x a) w) <$> probe a)) :
    v.length = bits (F a).Addr + (F a).w := by
  obtain ⟨w,_,rfl⟩ := OracleComp.mem_supportWith_map_iff.mp hv
  exact entry_word_length (d a) (x a) w

end EchoOT.BatchOT.Global.M6SimQPT
