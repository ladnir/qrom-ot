import EchoOT.BatchOT.Global.M6HonestQPTAddrWord
import EchoOT.BatchOT.Global.M6HonestQPTRecord
import EchoOT.BatchOT.Global.M6SimQPTReadEntry

/-! Read and update the reverse-chronological transcript with exact fallback
on every raw measurement reply. -/

noncomputable section
set_option backward.isDefEq.respectTransparency false
namespace EchoOT.BatchOT.Global.M6HonestQPTRecord

open Cslib Cslib.Quantum Cslib.Probability Cslib.Crypto.Protocols.UC.Quantum
open Turing.MultiTapeTM ComputableInPolyTime
open EchoOT.BatchOTq AuthenticatedLayout Compact SessionRouting
open M6HonestQPTSparse
open M6HonestQPTFrame (slice slice_lift)

variable {P : Params} {Sid : Type} [Session Sid]

theorem entry_shape (sid : Sid) (x : P.Addr) (v : P.Val x) :
    entry sid ⟨x,v⟩ = keyWord sid x ++ List.ofFn (mainEnc P x v) ++
      List.replicate (GlobalLayout.answerBits P - P.w) false := by
  change List.ofFn (Fin.append (encodeAddress sid ⟨.main,x⟩)
    (encodeAnswer (Sid := Sid) ⟨.main,x⟩ v)) = _
  rw [List.ofFn_fin_append]
  change keyWord sid x ++ List.ofFn (GlobalLayout.pad (Sid := Sid) .main (mainEnc P x v)) = _
  let n := GlobalLayout.answerBits P - P.w
  let u := Fin.append (mainEnc P x v) (fun _ : Fin n => false)
  have hle : P.w ≤ GlobalLayout.answerBits P := Nat.le_max_left _ _
  have h : P.w + n = GlobalLayout.answerBits P := Nat.add_sub_of_le hle
  have he : List.ofFn (GlobalLayout.pad (Sid := Sid) .main (mainEnc P x v)) = List.ofFn u := by
    change List.ofFn (fun i => u (Fin.cast h.symm i)) = _
    apply List.ext_getElem
    · simp only [List.length_ofFn,h]
    · intro i hi hj
      simp only [List.getElem_ofFn]
      rfl
  rw [he]
  simp [u,n,List.ofFn_fin_append,List.append_assoc]

private theorem value_from_record (sid : Sid) (x : P.Addr) (v : P.Val x) :
    slice (entry sid ⟨x,v⟩) (GlobalLayout.addressBits P Sid) P.w = List.ofFn (mainEnc P x v) := by
  rw [entry_shape]
  have ha : (keyWord sid x).length = GlobalLayout.addressBits P Sid := List.length_ofFn
  have hv : (List.ofFn (mainEnc P x v)).length = P.w := List.length_ofFn
  simpa only [ha,hv] using M6HonestQPTFrame.slice_append (keyWord sid x)
    (List.ofFn (mainEnc P x v)) (List.replicate (GlobalLayout.answerBits P - P.w) false)

/-- Find the newest relevant record. An unread address uses the explicitly
supplied default word, while found entries are sliced back to the native width. -/
def value (addressWidth valueWidth : ℕ) (key fallback : List Bool) (history : List (List Bool)) : List Bool :=
  ((lookup addressWidth key history).elim fallback (fun v => v.drop addressWidth)).take valueWidth

theorem value_exact (sid : Sid) (d : P.Table) (x : P.Addr) (t : List (Entry P)) :
    value (GlobalLayout.addressBits P Sid) P.w (keyWord sid x) (List.ofFn (mainEnc P x (d x)))
      (t.map (entry sid)) = List.ofFn (mainEnc P x (table d t x)) := by
  classical
  by_cases h : ∃ e ∈ t, e.1 = x
  · rw [value,lookup_hit sid d x t h]
    exact value_from_record sid x (table d t x)
  · have hn : ∀ e ∈ t, e.1 ≠ x := fun e he heq => h ⟨e,he,heq⟩
    have hs : table d t x = d x := by
      induction t with
      | nil => rfl
      | cons a ts ih =>
        rcases a with ⟨y,v⟩
        have hy : y ≠ x := hn ⟨y,v⟩ (by simp)
        rw [table,Function.update_of_ne (Ne.symm hy)]
        apply ih
        · exact fun hx => h ⟨hx.choose,List.mem_cons_of_mem _ hx.choose_spec.1,hx.choose_spec.2⟩
        · exact fun e he => hn e (List.mem_cons_of_mem _ he)
    rw [value,lookup_miss sid x t hn,hs]
    exact List.take_of_length_le (le_of_eq List.length_ofFn)

theorem value_lift {α : Type} {input : α ↪ List Bool} {aw vw : α → ℕ}
    {key default : α → List Bool} {history : α → List (List Bool)}
    (ha : ComputableInPolyTime aw input encUnary) (hv : ComputableInPolyTime vw input encUnary)
    (hk : ComputableInPolyTime key input encBits) (hd : ComputableInPolyTime default input encBits)
    (hh : ComputableInPolyTime history input (encList encBits)) :
    ComputableInPolyTime (fun a => value (aw a) (vw a) (key a) (default a) (history a)) input encBits := by
  have hl := lookup_ppt.comp (ha.prod (hk.prod hh))
  exact bitsTakeWithInput (optionElimWithInput hl hd
    (bitsDropWithInput (ComputableInPolyTime.snd _ _) (ha.comp (ComputableInPolyTime.fst _ _)))) hv

/-- Clip every ambient reply and use the encoded value only if validation
succeeds. Padding is added once, to the exact global entry width. -/
def checkedRecord (aw vw bw : ℕ) (key fallback raw : List Bool) (history : List (List Bool))
    (valid : Bool) : List Bool :=
  key.take aw ++ (if valid then raw.take vw else value aw vw key fallback history) ++
    List.replicate (bw-vw) false

theorem checkedRecord_exact (sid : Sid) (d : P.Table) (x : P.Addr) (t : List (Entry P)) (raw : Word P.w) :
    checkedRecord (GlobalLayout.addressBits P Sid) P.w (GlobalLayout.answerBits P)
      (keyWord sid x) (List.ofFn (mainEnc P x (d x))) (List.ofFn raw)
      (t.map (entry sid)) (M6SimQPT.mainValid x (List.ofFn raw)) =
      entry sid ⟨x,(Function.partialInv (mainEnc P x) raw).getD (table d t x)⟩ := by
  rw [checkedRecord,entry_shape,value_exact]
  have hk : (keyWord sid x).length = GlobalLayout.addressBits P Sid := List.length_ofFn
  have hr : (List.ofFn raw).length = P.w := List.length_ofFn
  rw [List.take_of_length_le (le_of_eq hk),List.take_of_length_le (le_of_eq hr)]
  change keyWord sid x ++ M6SimQPT.normalizeMain (table d t) x (List.ofFn raw) ++ _ =
    keyWord sid x ++ M6SimQPT.mainWord x ((Function.partialInv (mainEnc P x) raw).getD (table d t x)) ++ _
  rw [M6SimQPT.normalizeMain_eq]

theorem checkedRecord_bound (aw vw bw : ℕ) (key fallback raw : List Bool)
    (history : List (List Bool)) (valid : Bool) (h : vw ≤ bw) :
    (checkedRecord aw vw bw key fallback raw history valid).length ≤ aw+bw := by
  have hv : (if valid then raw.take vw else value aw vw key fallback history).length ≤ vw := by
    cases valid <;> exact List.length_take_le _ _
  simp only [checkedRecord,List.length_append,List.length_replicate]
  have hk := List.length_take_le aw key
  omega

theorem checkedRecord_lift {α : Type} {input : α ↪ List Bool} {aw vw bw : α → ℕ}
    {key default raw : α → List Bool} {history : α → List (List Bool)} {valid : α → Bool}
    (ha : ComputableInPolyTime aw input encUnary) (hv : ComputableInPolyTime vw input encUnary)
    (hb : ComputableInPolyTime bw input encUnary) (hk : ComputableInPolyTime key input encBits)
    (hd : ComputableInPolyTime default input encBits) (hr : ComputableInPolyTime raw input encBits)
    (hh : ComputableInPolyTime history input (encList encBits))
    (ht : ComputableInPolyTime valid input encBool) :
    ComputableInPolyTime (fun a => checkedRecord (aw a) (vw a) (bw a) (key a) (default a)
      (raw a) (history a) (valid a)) input encBits :=
  bitsAppend (bitsAppend (bitsTakeWithInput hk ha)
    (ht.ite (bitsTakeWithInput hr hv) (value_lift ha hv hk hd hh)))
    ((bitsReplicate false).comp (unary_sub' hb hv))

end EchoOT.BatchOT.Global.M6HonestQPTRecord
