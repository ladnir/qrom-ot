import QromOT.Efficiency.Sampling.PassiveEval

/-! # Foreign programming on a cold or prepared passive state -/

noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2400000
namespace QromOT.BatchOT.Global.CertifiedProfile

open Cslib Cslib.Quantum Cslib.Crypto Cslib.Crypto.Protocols.UC Cslib.Crypto.Protocols.UC.Quantum
open Cslib.Crypto.Protocols.UC.Quantum.Computational
open QromOT.BatchOTq AuthenticatedLayout CertifiedNetworkPorts CertifiedNetworkBounds
open QromOT.BatchOT.CertifiedHash
open CertifiedSender (KeyReplyPort Implementation)
open Turing.MultiTapeTM

variable {Sid : Type} [Session Sid] [DecidableEq Sid] {F : ℕ → Params}
  [∀ k, Nonempty (F k).Table] [∀ k, Nonempty (F k).Seed] [∀ k, Nonempty (F k).OutSeed]
  [∀ k, Nonempty {Δ : (F k).L // (F k).π Δ = 1}]
  [∀ k, Nonempty (F k).Salt] [∀ k, Nonempty (F k).Offset] [∀ k, Nonempty (F k).OutSalt]

variable (I : Instances F) (D : ∀ k, CertifiedNetworkCodecs.Fields (F k))
    (sid : Sid)

open CertifiedFixed FS AuthReceiverReplay CertifiedPartyUniform
open QromOT.BatchOTq.Compact.PassiveReduction
open AuthenticatedAbsorb (direct)
open AuthReceiverReplayCaller (writeCost)
open Cslib.Probability.PMF (uniformOfFintype)
variable {coords : ∀ k, Codecs (F k)} {s : ℕ} {sidCode : Sid ↪ BitString s}
  {port : KeyReplyPort F}
  {circuit : DoubleCircuit encUnary (Sid := fun _ => Sid) (s := fun _ => s) (fun _ => sidCode) coords (fun _ => sid)}

variable (c : ∀ k, BitCode (HonestPublicState (I.hide k)))
    (d : ∀ k, HonestPublicState (I.hide k))

open ComputableInPolyTime CertifiedPrefix
open Cslib.Encoding (undelimit dropDelimited)
open Cslib.Probability FullParallel CertifiedGate CertifiedSetupWords
variable {X : Type} {enc : X ↪ List Bool} {k : X → ℕ} {st msg : X → List Bool}

def oldHistory (Sid : Type) [Session Sid] (P : Params) (w : List Bool) :=
  (cacheCode (A P Sid) (B P)).enc (history P Sid w)

def passiveWrite (port : KeyReplyPort F)
    (sidCode : Sid ↪ BitString s) (coords : ∀ k, Codecs (F k))
    (k : ℕ) (w m : List Bool) : FunctionOracleComp (DeviceOperation ⊕ Empty) (List Bool × List Bool) :=
  let result := portResult sid (passiveTables sid sidCode coords k w) w m
  if result.2 = oldHistory Sid (F k) w then
    pure (encBool result.1,Encoding.delimit (word (c k) (passiveLocal I c d k w)) ++ result.2)
  else
    (fun z => (encBool result.1,Encoding.delimit z.1 ++ result.2)) <$>
      ProbOracleComp.sample (passiveReady I sid c d port sidCode coords k w)

omit [DecidableEq Sid] in
theorem longer_cache {P : Params} (l : Cache P Sid) (a : BitString (A P Sid) × BitString (B P))
    (as : Cache P Sid) :
    (cacheCode (A P Sid) (B P)).enc ((a :: as) ++ l) ≠
    (cacheCode (A P Sid) (B P)).enc l := by
  intro h
  have hh := congrArg List.length h
  rw [cache_length,cache_length,List.length_append,List.length_cons,add_mul] at hh
  have : 0 < (as.length + 1) * (2 * (A P Sid + B P) + 1) := by positivity
  omega

theorem passiveWrite_eq (port : KeyReplyPort F)
    (circuit : DoubleCircuit encUnary (Sid := fun _ => Sid) (s := fun _ => s)
      (fun _ => sidCode) coords (fun _ => sid))
    (p : Polynomial ℕ) (r : PPTParam 0) (w m : List Bool) :
    passiveStep I D sid c d port circuit p r (.inr true) w m =
      passiveWrite I sid c d port sidCode coords r.secParam w m := by
  dsimp only [passiveStep,rawStep,bodyStep]
  have hq : (realJoint F D sid).decodeQuery r.secParam (.inr true) m =
      .inr (originDecode Sid (undelimit m),.program (writesDecode (F r.secParam) sid (dropDelimited m))) := rfl
  rw [hq]
  simp only [deckHonest,honestClean,StateT.run,passiveWrite,portResult,oldHistory]
  rcases originDecode Sid (undelimit m) with _ | _ | ⟨i,_ | _⟩
  all_goals try (simp only [directProgram,ite_true]; rfl)
  by_cases hi : i = sid
  · simp only [directProgram,hi,ite_true]
    rfl
  · simp only [directProgram,hi,ite_false]
    cases writesDecode (F r.secParam) sid (dropDelimited m) with
    | nil => simp only [deltaBatch,List.map_nil,List.nil_append,ite_true]; rfl
    | cons a as =>
      simp only [deltaBatch,List.map_cons,ite_eq_right (longer_cache _ _ _)]
      erw [qLowerWith_bind,qLowerWith_sample,map_bind]
      simp only [passiveReady,ProbOracleComp.sample_map,Functor.map_map]
      conv_rhs => rw [← bind_pure_comp]
      apply congrArg (Bind.bind _)
      funext z
      erw [qLowerWith_pure,map_pure]
      rfl

end QromOT.BatchOT.Global.CertifiedProfile
