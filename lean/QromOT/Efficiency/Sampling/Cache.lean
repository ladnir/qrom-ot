import QromOT.Efficiency.Sampling.Kit
import QromOT.Efficiency.Simulator.Validity

/-! # Uniform state codecs for the ordered public write cache

Each entry is an address followed by the change to the raw answer. Order
and repeated addresses survive decoding. A malformed entry is replaced by
one fixed-width zero entry, without discarding the remaining frames.
-/
noncomputable section
namespace QromOT.BatchOT.Global.CertifiedFixed

open Cslib Cslib.Crypto.Protocols.UC Cslib.Crypto.Protocols.UC.Quantum
open Turing.MultiTapeTM ComputableInPolyTime CertifiedNetworkPorts CertifiedPartyUniform CertifiedPrefix
open Cslib.Encoding (undelimit dropDelimited undelimit_delimit_append dropDelimited_delimit_append)
set_option backward.isDefEq.respectTransparency false

def entryCode (a b : ℕ) := (BitCode.bits a).prod (BitCode.bits b)

def cacheCode (a b : ℕ) : WordCodec (List (BitString a × BitString b)) :=
  let read := fun w => (frames w).map (readWord (entryCode a b) (fun _ => false,fun _ => false))
  ⟨encList (word (entryCode a b)),read,by
    intro xs
    simp only [read,frames_encList,List.map_map]
    induction xs with
    | nil => rfl
    | cons x xs ih =>
      rw [List.map_cons,ih]
      exact congrArg (fun y => y :: xs) (readWord_word _ _ x)⟩

theorem cache_length {a b : ℕ} (c : List (BitString a × BitString b)) :
    ((cacheCode a b).enc c).length = c.length * (2 * (a + b) + 1) := by
  change (encList (word (entryCode a b)) c).length = _
  induction c with
  | nil => simp
  | cons x xs ih =>
    rw [encList_cons,List.length_append,Encoding.length_delimit,length_word,ih,List.length_cons,
      Nat.add_mul,Nat.one_mul]
    change 2 * (a+b) + 1 + _ = _
    omega

def cacheState {Y X : Type} {a b : ℕ} (split : Y ≃ X × List (BitString a × BitString b))
    (c : BitCode X) (d : X) : WordCodec Y where
  enc := split.toEmbedding.trans (encProd (word c) (cacheCode a b).enc)
  decode w := split.symm (readWord c d (undelimit w), (cacheCode a b).decode (dropDelimited w))
  decode_enc y := by
    simp only [Function.Embedding.trans_apply,Equiv.coe_toEmbedding,encProd_apply,
      undelimit_delimit_append,dropDelimited_delimit_append,readWord_word,
      WordCodec.decode_enc,Prod.mk.eta,Equiv.symm_apply_apply]

theorem cacheState_length {Y X : Type} {a b : ℕ} (split : Y ≃ X × List (BitString a × BitString b))
    (c : BitCode X) (d : X) (y : Y) :
    ((cacheState split c d).enc y).length =
      2 * c.width + 1 + (split y).2.length * (2 * (a + b) + 1) := by
  rw [cacheState,Function.Embedding.trans_apply,length_encProd,length_word,cache_length]
  rfl

variable {a b : ℕ → ℕ}

theorem entry_default (ha : ComputableInPolyTime a encUnary encUnary)
    (hb : ComputableInPolyTime b encUnary encUnary) :
    ComputableInPolyTime (fun k => word (entryCode (a k) (b k)) (fun _ => false,fun _ => false))
      encUnary encBits := by
  simp only [entryCode,word_prod]
  change ComputableInPolyTime (fun k => List.ofFn (fun _ : Fin (a k) => false) ++
    List.ofFn (fun _ : Fin (b k) => false)) encUnary encBits
  simp only [List.ofFn_const]
  fun_prop

theorem cache_normalize (ha : ComputableInPolyTime a encUnary encUnary)
    (hb : ComputableInPolyTime b encUnary encUnary) :
    ComputableInPolyTime (fun y : SizedWord => let c := cacheCode (a y.1) (b y.1)
      c.enc (c.decode y.2)) encSizedWord encBits := by
  let f := fun k => entryCode (a k) (b k)
  have hv : HasValidation f :=
    valid_prod (SimQPT.valid_bits ha) (SimQPT.valid_bits hb) ha
  have h := normalize_ppt f _ hv (entry_default ha hb)
  have hn := mapWithInput (f := fun z : SizedWord => fun w =>
      word (f z.1) (readWord (f z.1) (fun _ => false,fun _ => false) w))
    (computableInPolyTime_frames.comp (snd encUnary encBits))
    (h.comp ((((fst _ _).comp (fst _ _))).prod (snd _ _)))
  refine hn.of_enc_eq ?_
  intro z
  simp only [cacheCode,encBits_apply,Function.comp_apply]
  induction frames z.2 with
  | nil => rfl
  | cons x xs ih => rw [List.map_cons,List.map_cons,encList_cons,encList_cons,ih]; rfl

end QromOT.BatchOT.Global.CertifiedFixed
