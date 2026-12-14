import QromOT.Efficiency.Sampling.BankTime

/-! # The classical controller for the programming port -/

noncomputable section
namespace QromOT.BatchOT.Global.CertifiedFixed
open Cslib Cslib.Crypto.Protocols.UC Cslib.Crypto.Protocols.UC.Quantum
open Cslib.Crypto.Protocols.UC.GlobalPort (Caller)
open Cslib.Crypto.Protocols.UC.ProgrammableRO (Position)
open Turing.MultiTapeTM ComputableInPolyTime CertifiedHash
open AuthenticatedLayout AuthReceiverReplay SessionRouting CertifiedSetupWords
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 850000

variable {Sid : Type} [Session Sid] [DecidableEq Sid]
    {X : Type} {enc : X ↪ List Bool} {F : X → Params}

omit [DecidableEq Sid] in
theorem origin_ppt (Sid : Type) [Session Sid] :
    ComputableInPolyTime (originDecode Sid) encBits (originEnc Sid) := by
  refine ((inCode_poly (originEnc Sid)).ite id' (const (originEnc Sid .adversary))).of_enc_eq ?_
  intro w
  exact (originNorm_eq (Sid := Sid) w).symm

theorem cache_append {a b : ℕ} (w v : List (BitString a × BitString b)) :
    (cacheCode a b).enc (w ++ v) = (cacheCode a b).enc w ++ (cacheCode a b).enc v := by
  simp only [cacheCode]
  induction w with
  | nil => rfl
  | cons i w ih =>
    rw [List.cons_append,encList_cons,ih,encList_cons,List.append_assoc]

/-- The incoming state and the original answer function may be arbitrary.
Only foreign component writes need the answer algorithm. -/
theorem directProgram_ppt (target : Sid)
    (raw : ∀ x, Word (A (F x) Sid) → Word (B (F x)))
    (base : X → List Bool → List Bool)
    (history : ∀ x, Cache (F x) Sid) (msg : X → List Bool)
    (ha : ComputableInPolyTime (fun x => A (F x) Sid) enc encUnary)
    (hb : ComputableInPolyTime (fun x => B (F x)) enc encUnary)
    (hf : ComputableInPolyTime (Function.uncurry base) (encProd enc encBits) encBits)
    (hw : ComputableInPolyTime msg enc encBits)
    (hv : ComputableInPolyTime (fun y : X × List Bool =>
      inCode (entryEnc (F y.1) target) y.2) (encProd enc encBits) encBool)
    (hc : ComputableInPolyTime (fun x =>
      (cacheCode (A (F x) Sid) (B (F x))).enc (history x)) enc encBits)
    (he : ∀ j : Sid, j ≠ target → ∀ x (k : Key (F x)), BitString.ofList (B (F x))
      (base x (List.ofFn (encodeAddress j k))) = raw x (encodeAddress j k)) :
    ComputableInPolyTime (fun x =>
      let y := directProgram target (raw x) (originDecode Sid (Encoding.undelimit (msg x)))
        (writesDecode (F x) target (Encoding.dropDelimited (msg x))) (history x)
      (y.1,(cacheCode (A (F x) Sid) (B (F x))).enc y.2)) enc (encProd encBool encBits) := by
  classical
  have ho := (origin_ppt Sid).comp (ComputableInPolyTime.undelimit.comp hw)
  refine ComputableInPolyTime.finite_cases (branch := fun j x =>
    let y := directProgram target (raw x) j
      (writesDecode (F x) target (Encoding.dropDelimited (msg x))) (history x)
    (y.1,(cacheCode (A (F x) Sid) (B (F x))).enc y.2)) ho ?_
  rintro (_ | _ | ⟨j, _ | i⟩)
  all_goals try exact (const false).prod hc
  by_cases h : j = target
  · simp only [directProgram,h,ite_true]
    exact (const false).prod hc
  · simp only [directProgram,h,ite_false,cache_append]
    exact (const true).prod (bitsAppend
      (batch_decode_ppt (s := fun _ => j) ha hb (const _) hf
        (ComputableInPolyTime.dropDelimited.comp hw) hv raw (he j h)) hc)

end QromOT.BatchOT.Global.CertifiedFixed
