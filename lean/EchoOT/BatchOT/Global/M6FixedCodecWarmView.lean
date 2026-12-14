import EchoOT.BatchOT.Global.M6FixedCodecWarmWords
import EchoOT.BatchOT.Global.M6HonestQPTTagCheckFinish

namespace EchoOT.BatchOT.Global.M6FixedCodec

open Cslib Cslib.Crypto.Protocols.UC Cslib.Crypto.Protocols.UC.Quantum
open EchoOT.BatchOTq Compact M6NetworkCodecs M6NetworkPorts M6PartyUniform
open M6HonestQPTFrame
open M6HonestQPTTags (tagVector)

variable {P : Params}

theorem warmViewWord (D : Fields P) (v : PassiveView P) :
    word (M6SimQPT.view P D) v =
      word (flight1Code P) v.f1 ++ word (packetCode P) v.L ++ word (M6SimQPT.digestCode P) v.h ++
      word P.seedCode v.ρ ++ word (tagVector P D) v.tg ++ word D.outSeed v.ab ++ word P.outSaltCode v.ζ := by
  simp only [M6SimQPT.view,word_transfer,Equiv.coe_fn_mk,M6PartyUniform.word_prod,List.append_assoc]
  rfl

def warmViewF1 (_D : Fields P) (s : Word) : Word := slice s (0) (flight1Code P).width

theorem warmViewF1_exact (D : Fields P) (v : PassiveView P) :
    warmViewF1 D (word (M6SimQPT.view P D) v) = word (flight1Code P) v.f1 := by
  rw [warmViewF1,warmViewWord]
  let pre : Word := []
  let rest : Word := word (packetCode P) v.L ++ word (M6SimQPT.digestCode P) v.h ++ word (P.seedCode) v.ρ ++ word (tagVector P D) v.tg ++ word (D.outSeed) v.ab ++ word (P.outSaltCode) v.ζ
  have hp : pre.length = (0) := by
    simp only [pre,List.length_nil]
  rw [← hp]
  simpa only [pre,rest,word_length,List.append_assoc,List.nil_append,List.append_nil] using
    slice_append pre (word (flight1Code P) v.f1) rest

def warmViewPkt (_D : Fields P) (s : Word) : Word := slice s ((flight1Code P).width) (packetCode P).width

theorem warmViewPkt_exact (D : Fields P) (v : PassiveView P) :
    warmViewPkt D (word (M6SimQPT.view P D) v) = word (packetCode P) v.L := by
  rw [warmViewPkt,warmViewWord]
  let pre : Word := word (flight1Code P) v.f1
  let rest : Word := word (M6SimQPT.digestCode P) v.h ++ word (P.seedCode) v.ρ ++ word (tagVector P D) v.tg ++ word (D.outSeed) v.ab ++ word (P.outSaltCode) v.ζ
  have hp : pre.length = ((flight1Code P).width) := by
    simp only [pre,word_length]
  rw [← hp]
  simpa only [pre,rest,word_length,List.append_assoc,List.nil_append,List.append_nil] using
    slice_append pre (word (packetCode P) v.L) rest

def warmViewDigest (_D : Fields P) (s : Word) : Word := slice s ((flight1Code P).width + (packetCode P).width) (M6SimQPT.digestCode P).width

theorem warmViewDigest_exact (D : Fields P) (v : PassiveView P) :
    warmViewDigest D (word (M6SimQPT.view P D) v) = word (M6SimQPT.digestCode P) v.h := by
  rw [warmViewDigest,warmViewWord]
  let pre : Word := word (flight1Code P) v.f1 ++ word (packetCode P) v.L
  let rest : Word := word (P.seedCode) v.ρ ++ word (tagVector P D) v.tg ++ word (D.outSeed) v.ab ++ word (P.outSaltCode) v.ζ
  have hp : pre.length = ((flight1Code P).width + (packetCode P).width) := by
    simp only [pre,List.length_append,word_length]
  rw [← hp]
  simpa only [pre,rest,word_length,List.append_assoc,List.nil_append,List.append_nil] using
    slice_append pre (word (M6SimQPT.digestCode P) v.h) rest

def warmViewSeed (_D : Fields P) (s : Word) : Word := slice s ((flight1Code P).width + (packetCode P).width + (M6SimQPT.digestCode P).width) (P.seedCode).width

theorem warmViewSeed_exact (D : Fields P) (v : PassiveView P) :
    warmViewSeed D (word (M6SimQPT.view P D) v) = word (P.seedCode) v.ρ := by
  rw [warmViewSeed,warmViewWord]
  let pre : Word := word (flight1Code P) v.f1 ++ word (packetCode P) v.L ++ word (M6SimQPT.digestCode P) v.h
  let rest : Word := word (tagVector P D) v.tg ++ word (D.outSeed) v.ab ++ word (P.outSaltCode) v.ζ
  have hp : pre.length = ((flight1Code P).width + (packetCode P).width + (M6SimQPT.digestCode P).width) := by
    simp only [pre,List.length_append,word_length]
  rw [← hp]
  simpa only [pre,rest,word_length,List.append_assoc,List.nil_append,List.append_nil] using
    slice_append pre (word (P.seedCode) v.ρ) rest

def warmViewTags (D : Fields P) (s : Word) : Word := slice s ((flight1Code P).width + (packetCode P).width + (M6SimQPT.digestCode P).width + (P.seedCode).width) (tagVector P D).width

theorem warmViewTags_exact (D : Fields P) (v : PassiveView P) :
    warmViewTags D (word (M6SimQPT.view P D) v) = word (tagVector P D) v.tg := by
  rw [warmViewTags,warmViewWord]
  let pre : Word := word (flight1Code P) v.f1 ++ word (packetCode P) v.L ++ word (M6SimQPT.digestCode P) v.h ++ word (P.seedCode) v.ρ
  let rest : Word := word (D.outSeed) v.ab ++ word (P.outSaltCode) v.ζ
  have hp : pre.length = ((flight1Code P).width + (packetCode P).width + (M6SimQPT.digestCode P).width + (P.seedCode).width) := by
    simp only [pre,List.length_append,word_length]
  rw [← hp]
  simpa only [pre,rest,word_length,List.append_assoc,List.nil_append,List.append_nil] using
    slice_append pre (word (tagVector P D) v.tg) rest

def warmViewOutSeed (D : Fields P) (s : Word) : Word := slice s ((flight1Code P).width + (packetCode P).width + (M6SimQPT.digestCode P).width + (P.seedCode).width + (tagVector P D).width) (D.outSeed).width

theorem warmViewOutSeed_exact (D : Fields P) (v : PassiveView P) :
    warmViewOutSeed D (word (M6SimQPT.view P D) v) = word (D.outSeed) v.ab := by
  rw [warmViewOutSeed,warmViewWord]
  let pre : Word := word (flight1Code P) v.f1 ++ word (packetCode P) v.L ++ word (M6SimQPT.digestCode P) v.h ++ word (P.seedCode) v.ρ ++ word (tagVector P D) v.tg
  let rest : Word := word (P.outSaltCode) v.ζ
  have hp : pre.length = ((flight1Code P).width + (packetCode P).width + (M6SimQPT.digestCode P).width + (P.seedCode).width + (tagVector P D).width) := by
    simp only [pre,List.length_append,word_length]
  rw [← hp]
  simpa only [pre,rest,word_length,List.append_assoc,List.nil_append,List.append_nil] using
    slice_append pre (word (D.outSeed) v.ab) rest

def warmViewOutSalt (D : Fields P) (s : Word) : Word := slice s ((flight1Code P).width + (packetCode P).width + (M6SimQPT.digestCode P).width + (P.seedCode).width + (tagVector P D).width + (D.outSeed).width) (P.outSaltCode).width

theorem warmViewOutSalt_exact (D : Fields P) (v : PassiveView P) :
    warmViewOutSalt D (word (M6SimQPT.view P D) v) = word (P.outSaltCode) v.ζ := by
  rw [warmViewOutSalt,warmViewWord]
  let pre : Word := word (flight1Code P) v.f1 ++ word (packetCode P) v.L ++ word (M6SimQPT.digestCode P) v.h ++ word (P.seedCode) v.ρ ++ word (tagVector P D) v.tg ++ word (D.outSeed) v.ab
  let rest : Word := []
  have hp : pre.length = ((flight1Code P).width + (packetCode P).width + (M6SimQPT.digestCode P).width + (P.seedCode).width + (tagVector P D).width + (D.outSeed).width) := by
    simp only [pre,List.length_append,word_length]
  rw [← hp]
  simpa only [pre,rest,word_length,List.append_assoc,List.nil_append,List.append_nil] using
    slice_append pre (word (P.outSaltCode) v.ζ) rest

end EchoOT.BatchOT.Global.M6FixedCodec
