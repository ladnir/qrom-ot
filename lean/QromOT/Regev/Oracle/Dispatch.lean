import QromOT.Regev.Oracle.Test
import QromOT.Regev.Oracle.Encode
import QromOT.Efficiency.Sampling.Port

/-! # Uniform dispatch of the native address, including malformed words

Branch only on the eleven fixed purposes. The SID stays in the word, so the
program does not tabulate the namespace or the growing argument types. -/

noncomputable section
set_option backward.isDefEq.respectTransparency false
namespace QromOT.BatchOT.Global.RegevGates

open Cslib Cslib.Quantum Cslib.Crypto.Protocols.UC Cslib.Crypto.Protocols.UC.Quantum
open Turing.MultiTapeTM ComputableInPolyTime
open QromOT.BatchOT QromOT.BatchOTq FS.Growing CertifiedNetworkPorts CertifiedPartyUniform


open AuthenticatedLayout GlobalLayout CertifiedHash

variable {X Y : Type} {enc : X ↪ List Bool} {out : Y ↪ List Bool}
  {k : X → ℕ} {w : X → List Bool} {Sid : Type} [Session Sid]

private theorem dispatch (R : Row) (Sid : Type) [Session Sid]
    (hk : ComputableInPolyTime k enc encUnary) (hw : ComputableInPolyTime w enc encBits)
    (f : X → Y) (base : Y) (branch : ForeignSeed.Kind → X → Y)
    (hb : ∀ i, ComputableInPolyTime (branch i) enc out)
    (hbad : ∀ x, decodeAddress (P := params R (k x)) (Sid := Sid)
      (BitString.ofList _ (w x)) = none → f x = base)
    (hok : ∀ x (s : Sid) i (a : ForeignSeed.Arg (params R (k x)) i),
      encodeAddress s (key _ i a) = BitString.ofList _ (w x) → f x = branch i x) :
    ComputableInPolyTime f enc out := by
  let raw := fun x => BitString.ofList (addressBits (params R (k x)) Sid) (w x)
  have hr : ComputableInPolyTime (fun x => List.ofFn (raw x)) enc encBits :=
    normalize_ppt ((RegevRateWidths.address R Sid).comp hk) hw
  let good := fun i x => test Sid (params R (k x)) i (List.ofFn (raw x))
  let run := fun (l : List ForeignSeed.Kind) (x : X) =>
    l.foldr (fun i y => if good i x then branch i x else y) base
  have hp (l : List ForeignSeed.Kind) : ComputableInPolyTime (run l) enc out := by
    induction l with
    | nil => exact const base
    | cons i l ih => exact (test_ppt R Sid i hk hr).ite (hb i) ih
  have he (l : List ForeignSeed.Kind) (x : X)
      (hels : (∀ i ∈ l, good i x ≠ true) → f x = base) : f x = run l x := by
    induction l with
    | nil => exact hels (by simp)
    | cons i l ih =>
      change f x = if good i x then branch i x else run l x
      split
      · rename_i h
        obtain ⟨s,a,ha⟩ := (test_iff i (raw x)).mp h
        exact hok x s i a ha
      · rename_i h
        apply ih
        intro hrest
        apply hels
        intro j hj
        rcases List.mem_cons.mp hj with rfl | hj
        · exact h
        · exact hrest j hj
  apply (hp Finset.univ.toList).of_enc_eq
  intro x
  congr 1
  apply he
  intro h
  apply hbad x
  cases hd : decodeAddress (P := params R (k x)) (Sid := Sid) (BitString.ofList _ (w x)) with
  | none => rfl
  | some p =>
    rcases p with ⟨s,b,a⟩
    have hn (i : ForeignSeed.Kind) (z : ForeignSeed.Arg (params R (k x)) i) :
        encodeAddress s (key _ i z) ≠ raw x :=
      fun ha => h i (by simp) ((test_iff i (raw x)).mpr ⟨s,z,ha⟩)
    have hh := canonical hd
    exfalso
    cases b with
    | main => rcases a with ⟨d,z⟩; exact hn (.inl d) z hh
    | bind => exact hn (.inr none) a hh
    | first => exact hn (.inr (some false)) a hh
    | challenge => exact hn (.inr (some true)) a hh

theorem encode_ppt (R : Row) (Sid : Type) [Session Sid] :
    ComputableInPolyTime (encodeWords (Sid := fun _ => Sid) (coord R))
      (encProd (encProd encUnary encBits) encBits) encBits := by
  have hp := fst (encProd encUnary encBits) encBits
  refine dispatch (k := fun p : (ℕ × List Bool) × List Bool => p.1.1) (w := fun p => p.1.2) R Sid ((fst _ _).comp hp) ((snd _ _).comp hp) _ []
    (fun i p => answerWord R p.1.1 i p.2) (fun i => answerWord_ppt R i
      ((fst _ _).comp hp) (snd _ _)) ?_ ?_
  · intro x h
    simp only [encodeWords, nativeEncode, h]
  · intro x s i a h
    rw [encodeWords, ← h]
    exact nativeEncode_eq R _ s i a _

omit [Session Sid] in
private theorem cell_key {P : Params} (s : Sid) (i : ForeignSeed.Kind) (x : ForeignSeed.Arg P i) :
    ForeignSeed.cell (s, key P i x) = ⟨i,s,x⟩ := by
  rcases i with d | (_ | (_ | _)) <;> rfl

variable [DecidableEq Sid]

private def select (sid : Sid) (i : ForeignSeed.Kind) (j body : List Bool) : Route :=
  if j = word Session.wire sid then (true, (domainIndex (false,i), body))
  else (true, (domainIndex (true,i), j ++ body))

private theorem nativeRoute_eq (R : Row) (sid s : Sid) (k : ℕ)
    (i : ForeignSeed.Kind) (a : ForeignSeed.Arg (params R k) i) :
    nativeRoute Session.wire.enc (coord R k) sid (encodeAddress s (key (params R k) i a)) =
      select sid i (word Session.wire s) (word (argCode (params R k) i) a) := by
  rw [nativeRoute,decodeAddress_encode]
  dsimp only
  generalize he : ForeignSeed.cell (s, key (params R k) i a) = c
  rw [cell_key] at he
  subst c
  simp only [select, Function.Embedding.apply_eq_iff_eq]
  split
  · rfl
  · change (true, ((domainIndex (true,i)).val, List.ofFn (Fin.append
      (Session.wire.enc s) ((argCode (params R k) i).enc a)))) = _
    rw [List.ofFn_fin_append]
    rfl

omit [DecidableEq Sid] in
private theorem select_ppt (sid : Sid) (i : ForeignSeed.Kind) {j b : X → List Bool}
    (hj : ComputableInPolyTime j enc encBits) (hb : ComputableInPolyTime b enc encBits) :
    ComputableInPolyTime (fun x => select sid i (j x) (b x)) enc routeEncoding := by
  have he := decide_eq' hj (const (word Session.wire sid))
  have a : ComputableInPolyTime (fun x => (true, ((domainIndex (false,i)).val, b x)))
      enc routeEncoding := (const true).prod ((const _).prod hb)
  have c : ComputableInPolyTime (fun x => (true, ((domainIndex (true,i)).val, j x ++ b x)))
      enc routeEncoding := (const true).prod ((const _).prod (bitsAppend hj hb))
  exact (he.ite a c).of_enc_eq (by intro x; simp [select])

theorem route_ppt (R : Row) (sid : Sid) :
    ComputableInPolyTime (routeWords (Sid := fun _ => Sid)
      (s := fun _ => (Session.wire (Sid := Sid)).width) (fun _ => Session.wire.enc)
      (coord R) (fun _ => sid)) (encProd encUnary encBits) routeEncoding := by
  let raw := fun p : ℕ × List Bool =>
    BitString.ofList (addressBits (params R p.1) Sid) p.2
  have hr := normalize_ppt ((RegevRateWidths.address R Sid).comp (fst encUnary encBits))
    (snd encUnary encBits)
  refine dispatch R Sid (fst encUnary encBits) (snd encUnary encBits) _ (false,(0,[]))
    (fun i p => select sid i (sw Sid (List.ofFn (raw p)))
      (payload Sid (params R p.1) i (List.ofFn (raw p))))
    (fun i => select_ppt sid i (sw_ppt Sid hr) (payload_ppt R Sid i (fst _ _) hr)) ?_ ?_
  · intro p h
    simp only [routeWords, nativeRoute, h]
  · intro p s i a h
    unfold routeWords raw
    rw [← h, nativeRoute_eq, sw_frame, payload_frame]

end QromOT.BatchOT.Global.RegevGates
