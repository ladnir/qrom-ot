import EchoOT.BatchOT.Global.M6HonestQPTAddresses
import EchoOT.BatchOT.Global.M6SetupWordsParsing

/-! # Sparse record bytes and guarded primitive main-value decoding -/

noncomputable section
namespace EchoOT.BatchOT.Global.M6HonestQPTRecord

open Cslib Cslib.Crypto.Protocols.UC.Quantum Turing.MultiTapeTM
open EchoOT.BatchOTq AuthenticatedLayout Compact SessionRouting
open M6HonestQPTSparse

variable {P : Params} {Sid : Type} [Session Sid]

def entry (sid : Sid) : Entry P ↪ List Bool where
  toFun := fun ⟨a,v⟩ => M6SetupWords.entryEnc P sid ⟨⟨.main,a⟩,v⟩
  inj' := by
    rintro ⟨x,v⟩ ⟨y,u⟩ h
    have he := (M6SetupWords.entryEnc P sid).injective h
    cases he
    rfl

theorem entry_length (sid : Sid) (x : Entry P) :
    (entry sid x).length = GlobalLayout.addressBits P Sid + GlobalLayout.answerBits P := by
  rcases x with ⟨a,v⟩
  exact M6SetupWords.length_entryEnc sid ⟨⟨.main,a⟩,v⟩

/-- A candidate decoder followed by re-encoding, to give the actual typed
read its specified fallback on every invalid bit word. -/
def checkedDecode (parse : (a : P.Addr) → Word P.w → Option (P.Val a))
    (a : P.Addr) (w : Word P.w) : Option (P.Val a) :=
  (parse a w).filter (fun v => decide (mainEnc P a v = w))

theorem checkedDecode_eq_partialInv (parse : (a : P.Addr) → Word P.w → Option (P.Val a))
    (hleft : ∀ a v, parse a (mainEnc P a v) = some v) (a : P.Addr) (w : Word P.w) :
    checkedDecode parse a w = Function.partialInv (mainEnc P a) w := by
  apply Option.ext
  intro v
  constructor
  · intro h
    have hword : mainEnc P a v = w := by
      exact of_decide_eq_true (Option.filter_eq_some_iff.mp h).2
    subst w
    exact Function.partialInv_left (mainEnc P a).injective v
  · intro h
    have he : mainEnc P a v = w := by
      classical
      unfold Function.partialInv at h
      split at h
      next hw =>
        have hs := Option.some.inj h
        rw [← hs]
        exact Classical.choose_spec hw
      next => contradiction
    rw [← he]
    simp [checkedDecode, hleft]


/-- Full encoded address of a main-table word, using the same target tag as
the actual appended record. -/
def keyWord (sid : Sid) (x : P.Addr) : List Bool :=
  List.ofFn (encodeAddress sid ⟨.main,x⟩)

private theorem keyWord_injective (sid : Sid) : Function.Injective (keyWord (P := P) sid) := by
  intro x y h
  have he := List.ofFn_injective h
  have hp := congrArg (decodeAddress (P := P) (Sid := Sid)) he
  simp only [decodeAddress_encode] at hp
  cases hp
  rfl

theorem entry_head (sid : Sid) (x : Entry P) :
    (entry sid x).take (GlobalLayout.addressBits P Sid) = keyWord sid x.1 := by
  rcases x with ⟨x,v⟩
  change (List.ofFn (Fin.append (encodeAddress sid ⟨.main,x⟩)
    (encodeAnswer (Sid := Sid) ⟨.main,x⟩ v))).take _ = _
  rw [List.ofFn_fin_append]
  simp [keyWord]

/-- Newest matching record, by its full encoded address. Scanning considers
only the finite read history, including duplicates. -/
def lookup (width : ℕ) (key : List Bool) (records : List (List Bool)) : Option (List Bool) :=
  records.find? (fun w => decide (w.take width = key))

theorem lookup_hit (sid : Sid) (dflt : P.Table) (x : P.Addr) (t : List (Entry P))
    (h : ∃ e ∈ t, e.1 = x) :
    lookup (GlobalLayout.addressBits P Sid) (keyWord sid x) (t.map (entry sid)) =
      some (entry sid ⟨x,table dflt t x⟩) := by
  induction t with
  | nil => simp at h
  | cons y ts ih =>
    rcases y with ⟨y,v⟩
    by_cases hxy : y = x
    · subst y
      simp [lookup, entry_head, table, Function.update_self]
    · have hn : keyWord sid y ≠ keyWord sid x := fun he => hxy (keyWord_injective sid he)
      have ht : ∃ e ∈ ts, e.1 = x := by
        obtain ⟨e,he,heq⟩ := h
        rcases List.mem_cons.mp he with h' | hi
        · subst e
          exact (hxy heq).elim
        · exact ⟨e,hi,heq⟩
      rw [List.map_cons, lookup, List.find?_cons, entry_head]
      simp only [hn, decide_false]
      change lookup _ _ (ts.map (entry sid)) = _
      rw [ih ht, table, Function.update_of_ne (Ne.symm hxy)]

theorem lookup_miss (sid : Sid) (x : P.Addr) (t : List (Entry P))
    (h : ∀ e ∈ t, e.1 ≠ x) :
    lookup (GlobalLayout.addressBits P Sid) (keyWord sid x) (t.map (entry sid)) = none := by
  induction t with
  | nil => rfl
  | cons y ts ih =>
    have hn : keyWord sid y.1 ≠ keyWord sid x := fun he => h _ (by simp) (keyWord_injective sid he)
    rw [List.map_cons, lookup, List.find?_cons, entry_head]
    simp only [hn, decide_false]
    exact ih (fun e he => h e (List.mem_cons_of_mem _ he))

/-- Lookup work is uniform in the unary address width and in the complete
encoded read history. -/
theorem lookup_ppt :
    ComputableInPolyTime (fun a : ℕ × List Bool × List (List Bool) => lookup a.1 a.2.1 a.2.2)
      (encProd encUnary (encProd encBits (encList encBits))) (encOption encBits) := by
  unfold lookup
  apply ComputableInPolyTime.findWithInput
  · exact (ComputableInPolyTime.snd _ _).comp (ComputableInPolyTime.snd _ _)
  · let e := encProd encUnary (encProd encBits (encList encBits))
    have hw := ComputableInPolyTime.bitsTakeWithInput (ComputableInPolyTime.snd e encBits)
      ((ComputableInPolyTime.fst _ _).comp (ComputableInPolyTime.fst _ _))
    exact ComputableInPolyTime.decide_eq' hw
      ((ComputableInPolyTime.fst _ _).comp ((ComputableInPolyTime.snd _ _).comp (ComputableInPolyTime.fst _ _)))


end EchoOT.BatchOT.Global.M6HonestQPTRecord
