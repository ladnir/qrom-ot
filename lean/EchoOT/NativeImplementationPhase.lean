module

public import EchoOT.NativeImplementationDispatch
public import EchoOT.NativeImplementationCircuit

/-!
# Native routing of classically selected phase gates

Combining a selector with an original control uses a clean scratch wire.
The scratch is restored after the doubly controlled phase or the
three-controlled classical flip. Both instructions use bounded native gates.
-/

public section

namespace EchoOT.NativeImplementation

open Cslib.Quantum Turing.MultiTapeTM

@[expose] def toffoliCode (dst x y : ℕ) : GateCode := (false, dst, [x,y])

theorem toffoliCode_wellFormed {w : ℕ} (d x y : Fin w)
    (dx : d ≠ x) (dy : d ≠ y) (xy : x ≠ y) :
    (toffoliCode d.val x.val y.val).WellFormed w := by
  have hdx : d.val ≠ x.val := fun h => dx (Fin.ext h)
  have hdy : d.val ≠ y.val := fun h => dy (Fin.ext h)
  have hxy : x.val ≠ y.val := fun h => xy (Fin.ext h)
  simp [toffoliCode, GateCode.WellFormed, hdx, hdy, hxy, d.isLt, x.isLt, y.isLt]

theorem toffoliCode_step {w : ℕ} (d x y : Fin w) (v : Fin w → Bool) :
    GateCode.classicalStep (toffoliCode d.val x.val y.val) v =
      Function.update v d (v d ^^ (v x && v y)) := by
  simp only [toffoliCode, GateCode.classicalStep, d.isLt, dite_true, List.all_cons,
    List.all_nil, Bool.and_true, readBit_fin]

/-- Execute a doubly controlled flip only on enabled histories. -/
@[expose] def conditionalToffoli (sel scratch dst x y : ℕ) : List GateCode :=
  [toffoliCode scratch sel x, toffoliCode dst scratch y, toffoliCode scratch sel x]

@[simp] theorem conditionalToffoli_length (sel scratch dst x y : ℕ) :
    (conditionalToffoli sel scratch dst x y).length = 3 := rfl

theorem conditionalToffoli_polytime {X : Type} {code : X ↪ List Bool} {c s d a b : X → ℕ}
    (cTime : ComputableInPolyTime c code encUnary)
    (sTime : ComputableInPolyTime s code encUnary)
    (dTime : ComputableInPolyTime d code encUnary)
    (aTime : ComputableInPolyTime a code encUnary)
    (bTime : ComputableInPolyTime b code encUnary) :
    ComputableInPolyTime (fun x => conditionalToffoli (c x) (s x) (d x) (a x) (b x))
      code (encList encGateCode) := by
  unfold conditionalToffoli toffoliCode
  fun_prop

theorem conditionalToffoli_wellFormed {w : ℕ} (c s d x y : Fin w)
    (sc : s ≠ c) (sx : s ≠ x) (cx : c ≠ x)
    (ds : d ≠ s) (dy : d ≠ y) (sy : s ≠ y) :
    GateCode.IsClassical w (conditionalToffoli c.val s.val d.val x.val y.val) := by
  intro g mem
  simp only [conditionalToffoli, List.mem_cons, List.not_mem_nil, or_false] at mem
  rcases mem with rfl | rfl | rfl
  · exact ⟨rfl, toffoliCode_wellFormed s c x sc sx cx⟩
  · exact ⟨rfl, toffoliCode_wellFormed d s y ds dy sy⟩
  · exact ⟨rfl, toffoliCode_wellFormed s c x sc sx cx⟩

theorem conditionalToffoli_eval_ket {w : ℕ} (c s d x y : Fin w)
    (sc : s ≠ c) (sx : s ≠ x) (cx : c ≠ x) (dc : d ≠ c) (dx : d ≠ x)
    (ds : d ≠ s) (dy : d ≠ y) (sy : s ≠ y)
    (v : Fin w → Bool) (clean : v s = false) :
    Circuit.eval (Circuit.ofCodes w (conditionalToffoli c.val s.val d.val x.val y.val)) (ket v) =
      ket (if v c then GateCode.classicalStep (toffoliCode d.val x.val y.val) v else v) := by
  rw [Circuit.eval_ofCodes_ket (conditionalToffoli_wellFormed c s d x y sc sx cx ds dy sy)]
  congr 1
  simp only [conditionalToffoli, GateCode.classicalRun_cons, GateCode.classicalRun_nil, toffoliCode_step,
    clean, Bool.false_xor, Function.update_self, Function.update_of_ne (Ne.symm ds),
    Function.update_of_ne ds, Function.update_of_ne (Ne.symm dc), Function.update_of_ne (Ne.symm dx),
    Function.update_of_ne (Ne.symm sc), Function.update_of_ne (Ne.symm sx), Function.update_of_ne (Ne.symm sy),
    Bool.xor_self]
  funext j
  by_cases js : j = s
  · subst j
    by_cases selected : v c
    · simp [selected, clean, Ne.symm ds]
    · simp [selected, clean]
  · by_cases jd : j = d
    · subst j
      by_cases selected : v c
      · simp [selected, ds]
      · simp [selected, ds]
    · by_cases selected : v c
      · simp [selected, js, jd]
      · simp [selected, js, jd]

theorem phase_eval_ket {w : ℕ} (inv : Bool) (t c : Fin w) (ct : c ≠ t)
    (v : Fin w → Bool) :
    Circuit.eval (Circuit.ofPhaseCodes w [(true, inv, t.val, [c.val])]) (ket v) =
      (if v c && v t then (bif inv then -Complex.I else Complex.I) else 1) • ket v := by
  have hct : c.val ≠ t.val := fun h => ct (Fin.ext h)
  let e : Fin 2 ↪ Fin w := ⟨![c,t], by
    intro i j h
    fin_cases i <;> fin_cases j <;> simp_all [Matrix.cons_val_zero, Matrix.cons_val_one]⟩
  have placed : PhaseGateCode.toPlacedGate? w (true, inv, t.val, [c.val]) =
      some (PlacedGate.ctrlPhase inv e) := by
    have fits : c.val < w ∧ t.val < w ∧ c.val ≠ t.val := ⟨c.isLt, t.isLt, hct⟩
    simp only [PhaseGateCode.toPlacedGate?, dite_eq_left fits]
    rfl
  have codes : Circuit.ofPhaseCodes w [(true, inv, t.val, [c.val])] =
      [PlacedGate.ctrlPhase inv e] := by simp [Circuit.ofPhaseCodes, placed]
  rw [codes, Circuit.eval_cons, Circuit.eval_nil, PlacedGate.eval_ctrlPhase_ket]
  have first : e 0 = c := rfl
  have second : e 1 = t := rfl
  simp only [Fin.forall_fin_two, first, second, Bool.and_eq_true]

theorem phase_eval_noControl_ket {w : ℕ} (inv : Bool) (t : Fin w) (v : Fin w → Bool) :
    Circuit.eval (Circuit.ofPhaseCodes w [(true, inv, t.val, [])]) (ket v) =
      (if v t then (bif inv then -Complex.I else Complex.I) else 1) • ket v := by
  let e : Fin 1 ↪ Fin w := ⟨fun _ => t, fun i j _ => Subsingleton.elim i j⟩
  have placed : PhaseGateCode.toPlacedGate? w (true, inv, t.val, []) =
      some (PlacedGate.ctrlPhase inv e) := by
    simp only [PhaseGateCode.toPlacedGate?, dite_eq_left t.isLt]
    congr 2
    exact Function.Embedding.ext fun i => by fin_cases i; rfl
  have codes : Circuit.ofPhaseCodes w [(true, inv, t.val, [])] =
      [PlacedGate.ctrlPhase inv e] := by simp [Circuit.ofPhaseCodes, placed]
  rw [codes, Circuit.eval_cons, Circuit.eval_nil, PlacedGate.eval_ctrlPhase_ket]
  simp only [Fin.forall_fin_one]
  rfl

private theorem phaseCodes_append (w : ℕ) (left right : List PhaseGateCode) :
    Circuit.ofPhaseCodes w (left ++ right) = Circuit.ofPhaseCodes w left ++ Circuit.ofPhaseCodes w right := by
  simp only [Circuit.ofPhaseCodes, List.filterMap_append]

/-- Execute an already controlled phase only on enabled histories. -/
@[expose] def conditionalPhase (inv : Bool) (sel scratch target control : ℕ) : List PhaseGateCode :=
  let prepare := (false, toffoliCode scratch sel control)
  [prepare, (true, inv, target, [scratch]), prepare]

@[simp] theorem conditionalPhase_length (inv : Bool) (sel scratch target control : ℕ) :
    (conditionalPhase inv sel scratch target control).length = 3 := rfl

theorem conditionalPhase_polytime {X : Type} {code : X ↪ List Bool} {c s t d : X → ℕ} {inv : X → Bool}
    (invTime : ComputableInPolyTime inv code encBool)
    (cTime : ComputableInPolyTime c code encUnary)
    (sTime : ComputableInPolyTime s code encUnary)
    (tTime : ComputableInPolyTime t code encUnary)
    (dTime : ComputableInPolyTime d code encUnary) :
    ComputableInPolyTime (fun x => conditionalPhase (inv x) (c x) (s x) (t x) (d x))
      code (encList encPhaseGateCode) := by
  let C {T : Type} {out : T ↪ List Bool} (value : T) :
      ComputableInPolyTime (fun _ : X => value) code out := ComputableInPolyTime.const value
  have controls : ComputableInPolyTime (fun x => [c x, d x]) code (encList encUnary) :=
    ComputableInPolyTime.cons' cTime (ComputableInPolyTime.cons' dTime (C []))
  have prepare : ComputableInPolyTime (fun x => ((false, toffoliCode (s x) (c x) (d x)) : PhaseGateCode))
      code encPhaseGateCode :=
    (C false).prod ((C false).prod (sTime.prod controls))
  have phase : ComputableInPolyTime (fun x => ((true, inv x, t x, [s x]) : PhaseGateCode))
      code encPhaseGateCode :=
    (C true).prod (invTime.prod (tTime.prod (ComputableInPolyTime.cons' sTime (C []))))
  exact ComputableInPolyTime.cons' prepare
    (ComputableInPolyTime.cons' phase (ComputableInPolyTime.cons' prepare (C [])))

theorem conditionalPhase_wellFormed {w : ℕ} (inv : Bool) (c s t d : Fin w)
    (sc : s ≠ c) (sd : s ≠ d) (cd : c ≠ d) (st : s ≠ t) :
    ∀ g ∈ conditionalPhase inv c.val s.val t.val d.val, g.WellFormed w := by
  intro g mem
  simp only [conditionalPhase, List.mem_cons, List.not_mem_nil, or_false] at mem
  rcases mem with rfl | rfl | rfl
  · exact toffoliCode_wellFormed s c d sc sd cd
  · have h : t.val ≠ s.val := fun same => st (Fin.ext same.symm)
    simp [PhaseGateCode.WellFormed, t.isLt, s.isLt, h]
  · exact toffoliCode_wellFormed s c d sc sd cd

theorem conditionalPhase_eval_ket {w : ℕ} (inv : Bool) (c s t d : Fin w)
    (sc : s ≠ c) (sd : s ≠ d) (cd : c ≠ d) (st : s ≠ t) (dt : d ≠ t)
    (v : Fin w → Bool) (clean : v s = false) :
    Circuit.eval (Circuit.ofPhaseCodes w (conditionalPhase inv c.val s.val t.val d.val)) (ket v) =
      if v c then Circuit.eval (Circuit.ofPhaseCodes w [(true, inv, t.val, [d.val])]) (ket v)
      else ket v := by
  let g := toffoliCode s.val c.val d.val
  have one : GateCode.IsClassical w [g] := fun g' h => by
    obtain rfl : g' = g := List.mem_singleton.mp h
    exact ⟨rfl, toffoliCode_wellFormed s c d sc sd cd⟩
  have doPrepare (z : Fin w → Bool) :
      Circuit.eval (Circuit.ofPhaseCodes w [(false,g)]) (ket z) =
        ket (Function.update z s (z s ^^ (z c && z d))) := by
    rw [show ([(false,g)] : List PhaseGateCode) = [g].map (false, ·) from rfl,
      Circuit.ofPhaseCodes_map, Circuit.eval_ofCodes_ket one]
    simp [GateCode.classicalRun_cons, GateCode.classicalRun_nil, g, toffoliCode_step]
  have reformat : conditionalPhase inv c.val s.val t.val d.val =
      [(false,g)] ++ [(true,inv,t.val,[s.val])] ++ [(false,g)] := rfl
  rw [reformat, phaseCodes_append, Circuit.eval_append, phaseCodes_append,
    Circuit.eval_append, doPrepare, phase_eval_ket inv t s st, map_smul, doPrepare,
    phase_eval_ket inv t d dt]
  simp only [clean, Bool.false_xor, Function.update_self, Function.update_of_ne (Ne.symm sc),
    Function.update_of_ne (Ne.symm sd), Function.update_of_ne (Ne.symm st), Bool.xor_self]
  have reset : Function.update (Function.update v s (v c && v d)) s false = v := by
    funext j
    by_cases atScratch : j = s
    · simp [atScratch, clean]
    · simp [Function.update_of_ne atScratch]
  rw [reset]
  by_cases enabled : v c
  · simp [enabled]
  · simp [enabled]

end EchoOT.NativeImplementation
