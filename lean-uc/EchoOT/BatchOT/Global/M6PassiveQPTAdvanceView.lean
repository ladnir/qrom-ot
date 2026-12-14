import EchoOT.BatchOT.Global.M6PassiveQPTAdvanceFrame

/-! Projections for the five passive simulator flights. -/

noncomputable section
set_option backward.isDefEq.respectTransparency false
namespace EchoOT.BatchOT.Global.M6PassiveQPTAdvance

open Cslib Cslib.Crypto.Protocols.UC.Quantum
open EchoOT.BatchOT EchoOT.BatchOTq Compact M6NetworkCodecs M6NetworkPorts M6PartyUniform
open M6HonestQPTFrame M6FixedCodec
open M6SimQPT (active passiveStage view digestCode checks both)

variable {P : Params}

def tagStart (P : Params) : ℕ :=
  (flight1Code P).width + (packetCode P).width + (digestCode P).width + P.seedCode.width
def outSeedStart (D : Fields P) : ℕ := tagStart P + (checks P D (both zmod2Code)).width
def outSaltStart (D : Fields P) : ℕ := outSeedStart D + D.outSeed.width

def keys (D : Fields P) (s : Word) : Word :=
  encodeMessage P D [false,false] (s.take (flight1Code P).width)

def response (D : Fields P) (s : Word) : Word :=
  encodeMessage P D [true,false] (slice s (flight1Code P).width (packetCode P).width ++
    slice s (tagStart P) (checks P D (both zmod2Code)).width)

def correction (D : Fields P) (s u : Word) : Word :=
  encodeMessage P D [false,true] (slice s (outSeedStart D) D.outSeed.width ++ u)

def payload (D : Fields P) (s Y : Word) : Word :=
  encodeMessage P D [true,true] (slice s (outSaltStart D) P.outSaltCode.width ++ Y)

theorem viewWord (D : Fields P) (v : PassiveView P) :
    word (view P D) v = word (flight1Code P) v.f1 ++ word (packetCode P) v.L ++
      word (digestCode P) v.h ++ word P.seedCode v.ρ ++ word (checks P D (both zmod2Code)) v.tg ++
      word D.outSeed v.ab ++ word P.outSaltCode v.ζ := by
  unfold view
  rw [word_transfer]
  simp only [M6PartyUniform.word_prod,List.append_assoc]; rfl

theorem keys_exact (D : Fields P) (s : PassiveRuntime.Active P) :
    keys D (word (active P D) s) = word (realReply P D) (some (.keys s.v.f1)) := by
  rw [keys,activeWord,viewWord,← M6PartyUniform.length_word (flight1Code P) s.v.f1]
  simpa only [List.append_assoc,List.take_left] using encodeMessage_keys D s.v.f1

theorem response_exact (D : Fields P) (s : PassiveRuntime.Active P) :
    response D (word (active P D) s) = word (realReply P D) (some (.response (s.v.L,s.v.tg))) := by
  let pre := word (flight1Code P) s.v.f1 ++ word (packetCode P) s.v.L ++ word (digestCode P) s.v.h ++ word P.seedCode s.v.ρ
  have hs : pre.length = tagStart P := by
    simp only [pre,tagStart,List.length_append,M6PartyUniform.length_word]
  have ht := slice_append pre (word (checks P D (both zmod2Code)) s.v.tg)
    (word D.outSeed s.v.ab ++ word P.outSaltCode s.v.ζ ++ word (passiveStage P D) s.phase)
  have hl := slice_append (word (flight1Code P) s.v.f1) (word (packetCode P) s.v.L)
    (word (digestCode P) s.v.h ++ word P.seedCode s.v.ρ ++ word (checks P D (both zmod2Code)) s.v.tg ++
      word D.outSeed s.v.ab ++ word P.outSaltCode s.v.ζ ++ word (passiveStage P D) s.phase)
  rw [hs] at ht
  simp only [pre,M6PartyUniform.length_word,List.append_assoc] at ht hl
  rw [response,activeWord, viewWord]
  simp only [List.append_assoc,ht,hl]
  · have hx : word (flight4 P D) (s.v.L,s.v.tg) =
        word (packetCode P) s.v.L ++ word (checks P D (both zmod2Code)) s.v.tg :=
      M6PartyUniform.word_prod _ _ _
    rw [← hx,encodeMessage_response]

theorem correction_exact (D : Fields P) (s : PassiveRuntime.Active P) (u : P.Choice) :
    correction D (word (active P D) s) (word (choice P) u) =
      word (realReply P D) (some (.correction (s.v.ab,u))) := by
  let pre := word (flight1Code P) s.v.f1 ++ word (packetCode P) s.v.L ++ word (digestCode P) s.v.h ++
    word P.seedCode s.v.ρ ++ word (checks P D (both zmod2Code)) s.v.tg
  have hs : pre.length = outSeedStart D := by
    simp only [pre,outSeedStart,tagStart,List.length_append,M6PartyUniform.length_word]
  have ht := slice_append pre (word D.outSeed s.v.ab)
    (word P.outSaltCode s.v.ζ ++ word (passiveStage P D) s.phase)
  rw [hs] at ht
  simp only [pre,M6PartyUniform.length_word,List.append_assoc] at ht
  rw [correction,activeWord,viewWord]
  simp only [List.append_assoc,ht]
  have hx : word (flight5 P D) (s.v.ab,u) = word D.outSeed s.v.ab ++ word (choice P) u :=
    M6PartyUniform.word_prod _ _ _
  rw [← hx,encodeMessage_correction]

theorem payload_exact (D : Fields P) (s : PassiveRuntime.Active P) (Y : P.Pairs) :
    payload D (word (active P D) s) (word (pairs P D) Y) =
      word (realReply P D) (some (.payload (s.v.ζ,Y))) := by
  let pre := word (flight1Code P) s.v.f1 ++ word (packetCode P) s.v.L ++ word (digestCode P) s.v.h ++
    word P.seedCode s.v.ρ ++ word (checks P D (both zmod2Code)) s.v.tg ++ word D.outSeed s.v.ab
  have hs : pre.length = outSaltStart D := by
    simp only [pre,outSaltStart,outSeedStart,tagStart,List.length_append,M6PartyUniform.length_word]
  have ht := slice_append pre (word P.outSaltCode s.v.ζ) (word (passiveStage P D) s.phase)
  rw [hs] at ht
  simp only [pre,M6PartyUniform.length_word,List.append_assoc] at ht
  rw [payload,activeWord,viewWord]
  simp only [List.append_assoc,ht]
  have hx : word (flight6 P D) (s.v.ζ,Y) = word P.outSaltCode s.v.ζ ++ word (pairs P D) Y :=
    M6PartyUniform.word_prod _ _ _
  rw [← hx,encodeMessage_payload]

end EchoOT.BatchOT.Global.M6PassiveQPTAdvance
