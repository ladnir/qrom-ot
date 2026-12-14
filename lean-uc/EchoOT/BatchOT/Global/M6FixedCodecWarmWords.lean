import EchoOT.BatchOT.Global.M6FixedCodecWarmSlots

namespace EchoOT.BatchOT.Global.M6FixedCodec

open Cslib Cslib.Crypto.Protocols.UC Cslib.Crypto.Protocols.UC.Quantum
open EchoOT.BatchOT EchoOT.BatchOTq M6NetworkCodecs M6NetworkPorts M6PartyUniform
open EchoOT.BatchOTq.Compact.PassiveReduction (Warm)
open M6HonestQPTFrame

variable {P : Params}

structure WarmWords where
  view : Word
  corr : Word
  pad : Word
  choice : Word
  msgs : Word
  rPhase : Word
  sPhase : Word
  rOut : Word
  sOut : Word

def WarmWords.pack (r : WarmWords) : Word :=
  r.view ++ r.corr ++ r.pad ++ r.choice ++ r.msgs ++ r.rPhase ++ r.sPhase ++ r.rOut ++ r.sOut

def WarmWords.ofWarm (D : Fields P) (s : Warm P) : WarmWords :=
  ⟨word (M6SimQPT.view P D) s.view,word (option (M6NetworkCodecs.choice P)) s.corr,word (option (pairs P D)) s.pad,
    word (option (M6NetworkCodecs.choice P)) s.σ,word (option (pairs P D)) s.msgs,word (M6FixedCodec.rPhase P D) s.rph,
    word M6FixedCodec.sPhase s.sph,word (option (M6SimQPT.flight P D)) s.rout,
    word (option (M6SimQPT.flight P D)) s.sout⟩

def WarmWords.read (D : Fields P) (w : Word) : WarmWords :=
  ⟨warmViewAt D w,warmCorrAt D w,warmPadAt D w,warmChoiceAt D w,warmMsgsAt D w,
    warmRPhaseAt D w,warmSPhaseAt D w,warmROutAt D w,warmSOutAt D w⟩

theorem WarmWords.pack_ofWarm (D : Fields P) (s : Warm P) :
    (ofWarm D s).pack = word (honestWarm P D) s := (word_honestWarm D s).symm

theorem WarmWords.read_word (D : Fields P) (s : Warm P) :
    read D (word (honestWarm P D) s) = ofWarm D s := by
  simp only [read,ofWarm,warmViewAt_exact,warmCorrAt_exact,warmPadAt_exact,warmChoiceAt_exact,
    warmMsgsAt_exact,warmRPhaseAt_exact,warmSPhaseAt_exact,warmROutAt_exact,warmSOutAt_exact]

end EchoOT.BatchOT.Global.M6FixedCodec
