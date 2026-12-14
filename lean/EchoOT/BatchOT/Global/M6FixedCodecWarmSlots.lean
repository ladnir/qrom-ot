import EchoOT.BatchOT.Global.M6FixedCodecSenderWords
import EchoOT.BatchOT.Global.M6FixedCodecHonestUniform
import EchoOT.BatchOT.Global.M6FixedCodecSlices

/-! Fixed regions of the passive warm state. -/
namespace EchoOT.BatchOT.Global.M6FixedCodec
open Cslib Cslib.Crypto.Protocols.UC Cslib.Crypto.Protocols.UC.Quantum
open EchoOT.BatchOT EchoOT.BatchOTq M6NetworkCodecs M6NetworkPorts M6PartyUniform
open EchoOT.BatchOTq.Compact.PassiveReduction (Warm)
open M6HonestQPTFrame

variable {P : Params}

structure WarmLayout where
  view : ℕ
  choice : ℕ
  pairs : ℕ
  rPhase : ℕ
  flight : ℕ

def warmLayout (P : Params) (D : Fields P) : WarmLayout :=
  ⟨(M6SimQPT.view P D).width,(option (choice P)).width,(option (pairs P D)).width,
    (rPhase P D).width,(option (M6SimQPT.flight P D)).width⟩

theorem word_honestWarm (D : Fields P) (w : Warm P) :
    word (honestWarm P D) w =
      word (M6SimQPT.view P D) w.view ++ word (option (choice P)) w.corr ++
      word (option (pairs P D)) w.pad ++ word (option (choice P)) w.σ ++
      word (option (pairs P D)) w.msgs ++ word (rPhase P D) w.rph ++
      word sPhase w.sph ++ word (option (M6SimQPT.flight P D)) w.rout ++
      word (option (M6SimQPT.flight P D)) w.sout := by
  simp only [honestWarm,word_transfer,Equiv.coe_fn_mk,M6PartyUniform.word_prod,List.append_assoc]

theorem sPhase_width : sPhase.width = 2 := rfl

namespace WarmLayout

def corrOffset (l : WarmLayout) := l.view
def padOffset (l : WarmLayout) := l.corrOffset + l.choice
def choiceOffset (l : WarmLayout) := l.padOffset + l.pairs
def msgsOffset (l : WarmLayout) := l.choiceOffset + l.choice
def rPhaseOffset (l : WarmLayout) := l.msgsOffset + l.pairs
def sPhaseOffset (l : WarmLayout) := l.rPhaseOffset + l.rPhase
def rOutOffset (l : WarmLayout) := l.sPhaseOffset + 2
def sOutOffset (l : WarmLayout) := l.rOutOffset + l.flight

end WarmLayout

def warmViewAt (D : Fields P) (w : Word) : Word :=
  slice w (0) ((warmLayout P D).view)

theorem warmViewAt_exact (D : Fields P) (w : Warm P) :
    warmViewAt D (word (honestWarm P D) w) = word (M6SimQPT.view P D) w.view := by
  rw [warmViewAt,word_honestWarm]
  let pre : Word := []
  let rest : Word := word (option (choice P)) w.corr ++ word (option (pairs P D)) w.pad ++ word (option (choice P)) w.σ ++ word (option (pairs P D)) w.msgs ++ word (rPhase P D) w.rph ++ word sPhase w.sph ++ word (option (M6SimQPT.flight P D)) w.rout ++ word (option (M6SimQPT.flight P D)) w.sout
  have hp : pre.length = 0 := by
    simp only [pre,List.length_nil]
  rw [← hp]
  simpa only [pre,rest,word_length,warmLayout,List.append_assoc,List.nil_append,List.append_nil] using
    slice_append pre (word (M6SimQPT.view P D) w.view) rest

def warmCorrAt (D : Fields P) (w : Word) : Word :=
  slice w ((warmLayout P D).corrOffset) ((warmLayout P D).choice)

theorem warmCorrAt_exact (D : Fields P) (w : Warm P) :
    warmCorrAt D (word (honestWarm P D) w) = word (option (choice P)) w.corr := by
  rw [warmCorrAt,word_honestWarm]
  let pre : Word := word (M6SimQPT.view P D) w.view
  let rest : Word := word (option (pairs P D)) w.pad ++ word (option (choice P)) w.σ ++ word (option (pairs P D)) w.msgs ++ word (rPhase P D) w.rph ++ word sPhase w.sph ++ word (option (M6SimQPT.flight P D)) w.rout ++ word (option (M6SimQPT.flight P D)) w.sout
  have hp : pre.length = (warmLayout P D).corrOffset := by
    simp only [pre,WarmLayout.corrOffset,warmLayout,word_length]
  rw [← hp]
  simpa only [pre,rest,word_length,warmLayout,List.append_assoc,List.nil_append,List.append_nil] using
    slice_append pre (word (option (choice P)) w.corr) rest

def warmPadAt (D : Fields P) (w : Word) : Word :=
  slice w ((warmLayout P D).padOffset) ((warmLayout P D).pairs)

theorem warmPadAt_exact (D : Fields P) (w : Warm P) :
    warmPadAt D (word (honestWarm P D) w) = word (option (pairs P D)) w.pad := by
  rw [warmPadAt,word_honestWarm]
  let pre : Word := word (M6SimQPT.view P D) w.view ++ word (option (choice P)) w.corr
  let rest : Word := word (option (choice P)) w.σ ++ word (option (pairs P D)) w.msgs ++ word (rPhase P D) w.rph ++ word sPhase w.sph ++ word (option (M6SimQPT.flight P D)) w.rout ++ word (option (M6SimQPT.flight P D)) w.sout
  have hp : pre.length = (warmLayout P D).padOffset := by
    simp only [pre,WarmLayout.padOffset,WarmLayout.corrOffset,warmLayout,List.length_append,word_length]
  rw [← hp]
  simpa only [pre,rest,word_length,warmLayout,List.append_assoc,List.nil_append,List.append_nil] using
    slice_append pre (word (option (pairs P D)) w.pad) rest

def warmChoiceAt (D : Fields P) (w : Word) : Word :=
  slice w ((warmLayout P D).choiceOffset) ((warmLayout P D).choice)

theorem warmChoiceAt_exact (D : Fields P) (w : Warm P) :
    warmChoiceAt D (word (honestWarm P D) w) = word (option (choice P)) w.σ := by
  rw [warmChoiceAt,word_honestWarm]
  let pre : Word := word (M6SimQPT.view P D) w.view ++ word (option (choice P)) w.corr ++ word (option (pairs P D)) w.pad
  let rest : Word := word (option (pairs P D)) w.msgs ++ word (rPhase P D) w.rph ++ word sPhase w.sph ++ word (option (M6SimQPT.flight P D)) w.rout ++ word (option (M6SimQPT.flight P D)) w.sout
  have hp : pre.length = (warmLayout P D).choiceOffset := by
    simp only [pre,WarmLayout.choiceOffset,WarmLayout.padOffset,WarmLayout.corrOffset,warmLayout,List.length_append,word_length]
  rw [← hp]
  simpa only [pre,rest,word_length,warmLayout,List.append_assoc,List.nil_append,List.append_nil] using
    slice_append pre (word (option (choice P)) w.σ) rest

def warmMsgsAt (D : Fields P) (w : Word) : Word :=
  slice w ((warmLayout P D).msgsOffset) ((warmLayout P D).pairs)

theorem warmMsgsAt_exact (D : Fields P) (w : Warm P) :
    warmMsgsAt D (word (honestWarm P D) w) = word (option (pairs P D)) w.msgs := by
  rw [warmMsgsAt,word_honestWarm]
  let pre : Word := word (M6SimQPT.view P D) w.view ++ word (option (choice P)) w.corr ++ word (option (pairs P D)) w.pad ++ word (option (choice P)) w.σ
  let rest : Word := word (rPhase P D) w.rph ++ word sPhase w.sph ++ word (option (M6SimQPT.flight P D)) w.rout ++ word (option (M6SimQPT.flight P D)) w.sout
  have hp : pre.length = (warmLayout P D).msgsOffset := by
    simp only [pre,WarmLayout.msgsOffset,WarmLayout.choiceOffset,WarmLayout.padOffset,WarmLayout.corrOffset,warmLayout,List.length_append,word_length]
  rw [← hp]
  simpa only [pre,rest,word_length,warmLayout,List.append_assoc,List.nil_append,List.append_nil] using
    slice_append pre (word (option (pairs P D)) w.msgs) rest

def warmRPhaseAt (D : Fields P) (w : Word) : Word :=
  slice w ((warmLayout P D).rPhaseOffset) ((warmLayout P D).rPhase)

theorem warmRPhaseAt_exact (D : Fields P) (w : Warm P) :
    warmRPhaseAt D (word (honestWarm P D) w) = word (rPhase P D) w.rph := by
  rw [warmRPhaseAt,word_honestWarm]
  let pre : Word := word (M6SimQPT.view P D) w.view ++ word (option (choice P)) w.corr ++ word (option (pairs P D)) w.pad ++ word (option (choice P)) w.σ ++ word (option (pairs P D)) w.msgs
  let rest : Word := word sPhase w.sph ++ word (option (M6SimQPT.flight P D)) w.rout ++ word (option (M6SimQPT.flight P D)) w.sout
  have hp : pre.length = (warmLayout P D).rPhaseOffset := by
    simp only [pre,WarmLayout.rPhaseOffset,WarmLayout.msgsOffset,WarmLayout.choiceOffset,WarmLayout.padOffset,WarmLayout.corrOffset,warmLayout,List.length_append,word_length]
  rw [← hp]
  simpa only [pre,rest,word_length,warmLayout,List.append_assoc,List.nil_append,List.append_nil] using
    slice_append pre (word (rPhase P D) w.rph) rest

def warmSPhaseAt (D : Fields P) (w : Word) : Word :=
  slice w ((warmLayout P D).sPhaseOffset) (2)

theorem warmSPhaseAt_exact (D : Fields P) (w : Warm P) :
    warmSPhaseAt D (word (honestWarm P D) w) = word sPhase w.sph := by
  rw [warmSPhaseAt,word_honestWarm]
  let pre : Word := word (M6SimQPT.view P D) w.view ++ word (option (choice P)) w.corr ++ word (option (pairs P D)) w.pad ++ word (option (choice P)) w.σ ++ word (option (pairs P D)) w.msgs ++ word (rPhase P D) w.rph
  let rest : Word := word (option (M6SimQPT.flight P D)) w.rout ++ word (option (M6SimQPT.flight P D)) w.sout
  have hp : pre.length = (warmLayout P D).sPhaseOffset := by
    simp only [pre,WarmLayout.sPhaseOffset,WarmLayout.rPhaseOffset,WarmLayout.msgsOffset,WarmLayout.choiceOffset,WarmLayout.padOffset,WarmLayout.corrOffset,warmLayout,List.length_append,word_length]
  rw [← hp]
  simpa only [pre,rest,word_length,sPhase_width,List.append_assoc] using
    slice_append pre (word sPhase w.sph) rest

def warmROutAt (D : Fields P) (w : Word) : Word :=
  slice w ((warmLayout P D).rOutOffset) ((warmLayout P D).flight)

theorem warmROutAt_exact (D : Fields P) (w : Warm P) :
    warmROutAt D (word (honestWarm P D) w) = word (option (M6SimQPT.flight P D)) w.rout := by
  rw [warmROutAt,word_honestWarm]
  let pre : Word := word (M6SimQPT.view P D) w.view ++ word (option (choice P)) w.corr ++ word (option (pairs P D)) w.pad ++ word (option (choice P)) w.σ ++ word (option (pairs P D)) w.msgs ++ word (rPhase P D) w.rph ++ word sPhase w.sph
  let rest : Word := word (option (M6SimQPT.flight P D)) w.sout
  have hp : pre.length = (warmLayout P D).rOutOffset := by
    simp only [pre,WarmLayout.rOutOffset,WarmLayout.sPhaseOffset,WarmLayout.rPhaseOffset,WarmLayout.msgsOffset,WarmLayout.choiceOffset,WarmLayout.padOffset,WarmLayout.corrOffset,warmLayout,List.length_append,word_length,sPhase_width]
  rw [← hp]
  simpa only [pre,rest,word_length,warmLayout,List.append_assoc,List.nil_append,List.append_nil] using
    slice_append pre (word (option (M6SimQPT.flight P D)) w.rout) rest

def warmSOutAt (D : Fields P) (w : Word) : Word :=
  slice w ((warmLayout P D).sOutOffset) ((warmLayout P D).flight)

theorem warmSOutAt_exact (D : Fields P) (w : Warm P) :
    warmSOutAt D (word (honestWarm P D) w) = word (option (M6SimQPT.flight P D)) w.sout := by
  rw [warmSOutAt,word_honestWarm]
  let pre : Word := word (M6SimQPT.view P D) w.view ++ word (option (choice P)) w.corr ++ word (option (pairs P D)) w.pad ++ word (option (choice P)) w.σ ++ word (option (pairs P D)) w.msgs ++ word (rPhase P D) w.rph ++ word sPhase w.sph ++ word (option (M6SimQPT.flight P D)) w.rout
  let rest : Word := []
  have hp : pre.length = (warmLayout P D).sOutOffset := by
    simp only [pre,WarmLayout.sOutOffset,WarmLayout.rOutOffset,WarmLayout.sPhaseOffset,WarmLayout.rPhaseOffset,WarmLayout.msgsOffset,WarmLayout.choiceOffset,WarmLayout.padOffset,WarmLayout.corrOffset,warmLayout,List.length_append,word_length,sPhase_width]
  rw [← hp]
  simpa only [pre,rest,word_length,warmLayout,List.append_assoc,List.nil_append,List.append_nil] using
    slice_append pre (word (option (M6SimQPT.flight P D)) w.sout) rest

end EchoOT.BatchOT.Global.M6FixedCodec
