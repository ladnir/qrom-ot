import QromOT.Efficiency.Passive.NativeTime
import QromOT.Efficiency.Passive.AdvanceDispatch
/-! # Fresh-schedule certificate on arbitrary input words -/

noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1800000
namespace QromOT.BatchOT.Global.PassiveQPT

open Cslib Cslib.Quantum Cslib.Probability Cslib.Crypto.Protocols.UC Cslib.Crypto.Protocols.UC.Quantum
open QromOT.BatchOT QromOT.BatchOTq Compact SessionRouting ReceiverPhysicalTrigger
open PassiveQPTAdvance SimQPTExplicit SimQPT CertifiedNetworkPorts CertifiedNetworkCodecs
open CertifiedSimLower BasisGates ReceiverHonestProgram
open Turing.MultiTapeTM ComputableInPolyTime
open HonestQPTReadWord HonestQPTRecord HonestQPTFrame

variable {Sid : Type} [Session Sid] {F : ℕ → Params} (D : ∀ k, Fields (F k)) (sid : Sid)
  {AQ AR : ℕ → Type} {LA : (k : ℕ) → ℕ → AQ k → Type}
  (external : Computational.Presentation (fun k => LA k k) (fun k => netSpec (AQ k) (AR k)))

open HonestQPTState HonestQPTField HonestQPTSender CertifiedPartyUniform HonestQPTSparse
open HonestQPTTags (CheckIndex)
open QromOT.BatchOTq.Passive Receiver.Rows

variable {T : ∀ k, TapeFields (F k)}
  {H : ∀ k, RowHiding (F k)} {tl : ∀ k, BitCode (H k).Tail}
  (R : ReadFields F sid) (A : Algebra F D) (B : Crypto F D T)
  (M : MaskTails H tl) (I : CheckIndex F D) (d : ∀ k, Defaults (F k))

open HonestQPTAddrWord
open HonestQPTFirst (LocalWidths)


open CertifiedFixedCodec CertifiedRows

def firstKeys (P : Params) (n : List Bool) :=
  ((List.range (Fintype.card P.Row)).map (nonceKeys P n)).flatten

theorem firstKeys_exact (P : Params) (n : FirstNonce P) :
    firstKeys P (word (nonce P) n) = word (flight1Code P) (firstFlight n) := by
  rw [firstKeys,List.map_range_eq_ofFn]
  change _ = word ((P.keyCode.prod (both P.padCode)).pi _) (fun j => firstFlight n (P.rowEnum.symm j))
  rw [SimQPT.packed_vector]
  congr 1
  simp only [List.finRange,List.map_ofFn]
  congr 1
  exact funext (nonceKeys_word P n)

theorem firstKeys_lift {X : Type} {i : X ↪ List Bool} {k : X → ℕ} {n : X → List Bool}
    (w : FieldWidths F D T) (hk : ComputableInPolyTime k i encUnary)
    (hn : ComputableInPolyTime n i encBits) :
    ComputableInPolyTime (fun x => firstKeys (F (k x)) (n x)) i encBits := by
  let p := ComputableInPolyTime.fst i encUnary
  let a := w.key.comp (hk.comp p)
  let b := unary_mul' (const 2) (w.pad.comp (hk.comp p))
  let row := unary_add' a (unary_add' b b)
  have h := bitsTakeWithInput (slice_lift (hn.comp p) (unary_mul' (ComputableInPolyTime.snd i encUnary) row) row)
    (unary_add' a b)
  exact bitsFlatten (mapWithInput (ComputableInPolyTime.range.comp (w.rows.comp hk))
    (f := fun a => nonceKeys (F (k a)) (n a)) h)

def freshView (k _cap : ℕ) (s : List Bool) :=
  let n := s.take (nonce (F k)).width
  let r := (s.drop (nonce (F k)).width).drop (F k).seedCode.width
  let y := r.drop (D k).outSeed.width
  let z := y.drop (sendCoins (F k) (T k)).width
  let l := (rows (F k) (both (tl k))).width
  nativeView D sid external R A B M I d k (firstKeys (F k) n) (r.take (D k).outSeed.width)
    (y.take (sendCoins (F k) (T k)).width) (z.take l) (z.drop l)

private theorem takePrefix {X : Type} (c : BitCode X) (x : X) (s : List Bool) :
    (word c x ++ s).take c.width = word c x := by
  simpa only [length_word] using (List.take_left (l₁ := word c x) (l₂ := s))

private theorem dropPrefix {X : Type} (c : BitCode X) (x : X) (s : List Bool) :
    (word c x ++ s).drop c.width = s := by
  simpa only [length_word] using (List.drop_left (l₁ := word c x) (l₂ := s))

theorem freshView_exact (hd : ∀ k, R.fallback k = (d k).table) :
    FreshExact (T := T) (tail := tl) sid external (freshView D sid external R A B M I d) d := by
  intro k cap pos hp c
  simp only [freshView,fresh,CertifiedFixedCodec.word_transfer,Equiv.coe_fn_mk,CertifiedPartyUniform.word_prod,
    takePrefix,dropPrefix,firstKeys_exact]
  exact nativeView_exact D sid external R A B M I d k pos cap hp (hd k) c

theorem freshView_ppt (w : FieldWidths F D T) (wa : LocalWidths F) (htl : HasWidth tl)
    (hv : HasValidation (fun j => (F j).seedCode))
    (hd : ComputableInPolyTime (fun j => word (F j).seedCode (d j).seed) encUnary encBits) :
    FreshPPT sid external (freshView D sid external R A B M I d) := by
  let hk := ComputableInPolyTime.fst encUnary (encProd encUnary encBits)
  let hs := (ComputableInPolyTime.snd encUnary encBits).comp
    (ComputableInPolyTime.snd encUnary (encProd encUnary encBits))
  have hw : HasWidth (fun j => rows (F j) (both (tl j))) :=
    width_pi (width_pi htl (const 2)) w.rows
  let hn := (nonceWidth w).comp hk
  let hr := bitsDropWithInput (bitsDropWithInput hs hn) (w.seed.comp hk)
  let hy := bitsDropWithInput hr (w.outSeed.comp hk)
  let hz := bitsDropWithInput hy ((sendTape_width w).comp hk)
  exact nativeView_lift D sid external R A B M I d w wa htl hv hd hk
    (firstKeys_lift D w hk (bitsTakeWithInput hs hn)) (bitsTakeWithInput hr (w.outSeed.comp hk))
    (bitsTakeWithInput hy ((sendTape_width w).comp hk))
    (bitsTakeWithInput hz (hw.comp hk)) (bitsDropWithInput hz (hw.comp hk))

end QromOT.BatchOT.Global.PassiveQPT
