import QromOT.Efficiency.Reduction.Codec.WarmSlots

namespace QromOT.BatchOT.Global.CertifiedFixedCodec

open Cslib Cslib.Crypto.Protocols.UC Cslib.Crypto.Protocols.UC.Quantum
open QromOT.BatchOT QromOT.BatchOTq CertifiedNetworkCodecs CertifiedNetworkPorts CertifiedPartyUniform
open QromOT.BatchOTq.Compact.PassiveReduction (Warm)
open HonestQPTFrame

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
  ⟨word (SimQPT.view P D) s.view,word (option (CertifiedNetworkCodecs.choice P)) s.corr,word (option (pairs P D)) s.pad,
    word (option (CertifiedNetworkCodecs.choice P)) s.σ,word (option (pairs P D)) s.msgs,word (CertifiedFixedCodec.rPhase P D) s.rph,
    word CertifiedFixedCodec.sPhase s.sph,word (option (SimQPT.flight P D)) s.rout,
    word (option (SimQPT.flight P D)) s.sout⟩

def WarmWords.read (D : Fields P) (w : Word) : WarmWords :=
  ⟨warmViewAt D w,warmCorrAt D w,warmPadAt D w,warmChoiceAt D w,warmMsgsAt D w,
    warmRPhaseAt D w,warmSPhaseAt D w,warmROutAt D w,warmSOutAt D w⟩

theorem WarmWords.pack_ofWarm (D : Fields P) (s : Warm P) :
    (ofWarm D s).pack = word (honestWarm P D) s := (word_honestWarm D s).symm

theorem WarmWords.read_word (D : Fields P) (s : Warm P) :
    read D (word (honestWarm P D) s) = ofWarm D s := by
  simp only [read,ofWarm,warmViewAt_exact,warmCorrAt_exact,warmPadAt_exact,warmChoiceAt_exact,
    warmMsgsAt_exact,warmRPhaseAt_exact,warmSPhaseAt_exact,warmROutAt_exact,warmSOutAt_exact]

end QromOT.BatchOT.Global.CertifiedFixedCodec
