import QromOT.Efficiency.Simulator.Pure
import CslibFrontier.Computability.Machines.Turing.MultiTape.Internal.PolyTimeListLookup
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.Degree.BitString.Cut

/-! # Uniform deterministic implementation of the full-corruption mailbox -/

noncomputable section
set_option backward.isDefEq.respectTransparency false
namespace QromOT.BatchOT.Global.SimQPT

open Cslib Cslib.Probability Cslib.Crypto.Protocols.UC Cslib.Crypto.Protocols.UC.Quantum
open Turing.MultiTapeTM DepWordInterface CertifiedPartyUniform
open QromOT.BatchOTq CertifiedNetworkPorts CertifiedNetworkCodecs CertifiedProfile
open HonestQPTState (TapeFields)

variable {Sid : Type} [Session Sid] [DecidableEq Sid] {F : ℕ → Params}
  [∀ k, Nonempty (F k).Table] [∀ k, Nonempty (F k).Seed] [∀ k, Nonempty (F k).OutSeed]
  [∀ k, Nonempty {Δ : (F k).L // (F k).π Δ = 1}]
  [∀ k, Nonempty (F k).Salt] [∀ k, Nonempty (F k).Offset] [∀ k, Nonempty (F k).OutSalt]
  (I : Instances F) (D : ∀ k, Fields (F k)) (sid : Sid)
  (T : ∀ k, TapeFields (F k)) (tail : ∀ k, BitCode (I.hide k).Tail)
  (draw : Samplers I sid) (fallback : ∀ k C, NativeState I sid k C)


variable {AQ AR : ℕ → Type} {LA : (k : ℕ) → ℕ → AQ k → Type}
  (external : Computational.Presentation (fun k => LA k k) (fun k => netSpec (AQ k) (AR k)))


def mailboxCommand {P : Params} : AuthenticatedReceiver.Control P → Fin 6
  | .inl _ => 0
  | .inr (.deliver _) => 1
  | .inr (.read i) => if i = 0 then 2 else 3
  | .inr (.inject i _) => if i = 0 then 4 else 5

def mailboxMessage {P : Params} (D : Fields P) :
    AuthenticatedReceiver.Control P → List Bool
  | .inr (.inject _ m) => word (realReply P D) (some m)
  | _ => word (realReply P D) none

def mailboxWords (partyNone netNone : List Bool) (width : ℕ)
    (op : Fin 6) (msg state : List Bool) : List Bool × List Bool :=
  match op.val with
  | 0 => (false :: partyNone,state)
  | 1 => (true :: netNone,state)
  | 2 => (true :: state.take width,state)
  | 3 => (true :: state.drop width,state)
  | 4 => (true :: netNone,msg ++ state.drop width)
  | _ => (true :: netNone,state.take width ++ msg)

theorem mailboxWords_ppt {α : Type} {enc : α ↪ List Bool}
    {partyNone netNone msg state : α → List Bool} {width : α → ℕ} {op : α → Fin 6}
    (hp : ComputableInPolyTime partyNone enc encBits)
    (hn : ComputableInPolyTime netNone enc encBits)
    (hw : ComputableInPolyTime width enc encUnary)
    (ho : ComputableInPolyTime op enc (encFinite (Fin 6)))
    (hm : ComputableInPolyTime msg enc encBits)
    (hs : ComputableInPolyTime state enc encBits) :
    ComputableInPolyTime (fun x => mailboxWords (partyNone x) (netNone x) (width x)
      (op x) (msg x) (state x)) enc (encProd encBits encBits) := by
  open ComputableInPolyTime in
  have ht : ComputableInPolyTime (fun x => (state x).take (width x)) enc encBits :=
    ComputableInDegree.bitsTake.computableInPolyTime.comp (hs.prod hw)
  open ComputableInPolyTime in
  have hd : ComputableInPolyTime (fun x => (state x).drop (width x)) enc encBits :=
    (dropUnary (encA := encBool)).comp (hs.prod hw)
  refine ComputableInPolyTime.finite_cases (branch := fun j x => mailboxWords (partyNone x) (netNone x) (width x) j (msg x) (state x)) ho ?_
  intro j
  fin_cases j
  · change ComputableInPolyTime (fun x => (false :: partyNone x,state x)) enc _
    fun_prop
  · change ComputableInPolyTime (fun x => (true :: netNone x,state x)) enc _
    fun_prop
  · change ComputableInPolyTime (fun x => (true :: (state x).take (width x),state x)) enc _
    fun_prop
  · change ComputableInPolyTime (fun x => (true :: (state x).drop (width x),state x)) enc _
    fun_prop
  · change ComputableInPolyTime
      (fun x => (true :: netNone x,msg x ++ (state x).drop (width x))) enc _
    fun_prop
  · change ComputableInPolyTime
      (fun x => (true :: netNone x,(state x).take (width x) ++ msg x)) enc _
    fun_prop

theorem mailboxWords_eq {P : Params} (D : Fields P)
    (q : AuthenticatedReceiver.Control P) (s : (Option (FS.Message P)) × (Option (FS.Message P))) :
    mailboxWords (word (partyReply P D) none) (word (realReply P D) none)
      (realReply P D).width (mailboxCommand q) (mailboxMessage D q) (word (mail P D) s) =
        (encSum (word (partyReply P D)) (word (realReply P D)) (mailboxStep q s).1,
          word (mail P D) (mailboxStep q s).2) := by
  have htake : (word (mail P D) s).take (realReply P D).width = word (realReply P D) s.1 := by
    rw [mail,word_prod,← length_word (realReply P D) s.1]
    simp
  have hdrop : (word (mail P D) s).drop (realReply P D).width = word (realReply P D) s.2 := by
    rw [mail,word_prod,← length_word (realReply P D) s.1]
    simp
  rcases q with _ | q
  · rfl
  cases q with
  | deliver => rfl
  | read i =>
    rcases fin_two_cases i with rfl | rfl
    · simp [mailboxWords,mailboxCommand,mailboxStep,htake,encSum_inr]
    · simp [mailboxWords,mailboxCommand,mailboxStep,hdrop,encSum_inr]
  | inject i msg =>
    rcases fin_two_cases i with rfl | rfl
    · simp only [mailboxWords,mailboxCommand,mailboxMessage,mailboxStep,encSum_inr,ite_true]; rw [hdrop,mail]; simp only [word_prod]; rfl
    · have hn : (1 : Fin 2) ≠ 0 := by decide
      simp only [mailboxWords,mailboxCommand,mailboxMessage,mailboxStep,encSum_inr,hn,ite_false]; rw [htake,mail,word_prod]

theorem full_codec (k : ℕ) (s : (machine I sid draw k full).State) :
    (codec I D sid T tail draw fallback k full).enc s =
      word (mail (F k) (D k)) ((fullState I sid draw k) ▸ s) := by
  have h₀ : full ≠ ∅ := by decide
  have hs : full ≠ {0} := by decide
  have hr : full ≠ {1} := by decide
  show word (stateCode I D sid T tail k full) s = _
  simp only [stateCode, nativeCode, codeAt, h₀, hs, hr, dite_false, word, BitCode.transfer_enc,
    Equiv.cast_apply]
  exact congrArg List.ofFn rfl

abbrev fullParam (p : PPTParam 2) : PPTParam 2 := { p with corrupted := full }

theorem full_program (p : PPTParam 2) (req : (exported D external).Channel × List Bool) (s : List Bool) :
    Step I D sid T tail draw fallback external (fullParam p) req s =
      pure (mailboxWords (word (partyReply (F p.secParam) (D p.secParam)) none)
        (word (realReply (F p.secParam) (D p.secParam)) none)
        (realReply (F p.secParam) (D p.secParam)).width
        (mailboxCommand ((exported D external).decodeQuery p.secParam req.1 req.2))
        (mailboxMessage (D p.secParam) ((exported D external).decodeQuery p.secParam req.1 req.2))
        ((codec I D sid T tail draw fallback p.secParam full).enc
          ((codec I D sid T tail draw fallback p.secParam full).decode s))) := by
  rw [full_word I D sid T tail draw fallback external (fullParam p) rfl]
  dsimp only [fullParam]
  simp only [full_codec]
  rw [mailboxWords_eq]
  rfl

end QromOT.BatchOT.Global.SimQPT
