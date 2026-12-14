import QromOT.Efficiency.Sampling.SenderDispatch
import QromOT.Efficiency.Reduction.Codec.SchedulePPT

/-! Connect the packed network operation to the native stamped dispatch. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 3000000
namespace QromOT.BatchOT.Global.CertifiedProfile

open Cslib Cslib.Quantum Cslib.Crypto Cslib.Crypto.Protocols.UC Cslib.Crypto.Protocols.UC.Quantum
open Cslib.Crypto.Protocols.UC.Quantum.Computational
open QromOT.BatchOTq AuthenticatedLayout CertifiedNetworkPorts CertifiedNetworkBounds
open QromOT.BatchOT.CertifiedHash AuthReceiverReplay
open CertifiedSender (KeyReplyPort)
open Turing.MultiTapeTM ComputableInPolyTime
open CertifiedFixed FS CertifiedGate CertifiedRows CertifiedPrefix CertifiedSetupWords CertifiedFixedCodec HonestQPTFrame CertifiedPartyUniform
open CertifiedNetworkCodecs (realReply schedule Fields partyReply)

open Cslib.Encoding (undelimit dropDelimited)

variable {Sid : Type} [Session Sid] [DecidableEq Sid] {F : ℕ → Params}
  [∀ k, Nonempty (F k).Seed] [∀ k, Nonempty (F k).OutSeed]
variable (I : Instances F) (D : ∀ k, Fields (F k))
    (T : ∀ k, HonestQPTState.TapeFields (F k)) (sid : Sid)
    (d : ∀ k, KeyMemory.Coins (F k) × KeyMemory.Memory (F k))
variable {coords : ∀ k, Codecs (F k)} {s : ℕ} {sidCode : Sid ↪ BitString s}

def senderSchedule (tick : ℕ → Word → Bool → Word → Word × Word)
    (k : ℕ) (w m : Word) : Word × Word :=
  let y := senderLocal (senderCode D T) d k w
  let x := readWord (schedule (F k) (D k)) (.read 0) m
  let result := senderScheduleWord (T k) (D k) (tick k w)
    (word (senderCode D T k) y) (word (schedule (F k) (D k)) x)
  (result.1,Encoding.delimit result.2 ++
    (cacheCode (A (F k) Sid) (B (F k))).enc (history (F k) Sid w))

def senderRoutedSchedule (tick : ℕ → Word → Bool → Word → Word × Word)
    (k : ℕ) (w m : Word) : Word × Word :=
  if m.headD false then
    let r := senderSchedule (Sid := Sid) D T d tick k w (m.drop 1)
    (true :: r.1,r.2)
  else
    (false :: List.replicate (partyReply (F k) (D k)).width false,keepSender (senderCode D T) d Sid k w)

theorem senderSchedule_eq (port : KeyReplyPort F)
    (circuit : DoubleCircuit encUnary (Sid := fun _ => Sid) (s := fun _ => s)
      (fun _ => sidCode) coords (fun _ => sid))
    (p : Polynomial ℕ) (tick : ℕ → Word → Bool → Word → Word × Word)
    (r : PPTParam 0) (w m : Word)
    (htick : ∀ b mem,
      let k := r.secParam
      let c := (senderLocal (senderCode D T) d k w).1
      let tab := deckTables (code := fun _ => sidCode) (C := coords) (sid := fun _ => sid)
        k (parseHeader port k w) c sid
      let out := KeyMemory.tickAt tab.main tab.bind ⟨tab.first,tab.challenge⟩ b mem
      tick k w b (word (senderCode D T k) (c,mem)) =
        (word (realReply (F k) (D k)) out.1,word (senderCode D T k) (c,out.2))) :
    rawStep port (realJoint F D sid) (realPresentation F D sid).lend
      (fun k => deckSender circuit k (I.key k) k (p.eval k))
      (fun k _ => cacheState (a := A (F k) Sid) (b := B (F k)) (Equiv.refl _) (senderCode D T k) (d k))
      (fun _ => Fin.valEmbedding) r (.inl (.inr ()),m) w =
    pure (senderRoutedSchedule (Sid := Sid) D T d tick r.secParam w m) := by
  let k := r.secParam
  let y := senderLocal (senderCode D T) d k w
  let tab := deckTables (code := fun _ => sidCode) (C := coords) (sid := fun _ => sid)
    k (parseHeader port k w) y.1 sid
  have hstep (req : Word) := senderScheduleWord_exact (T k) (D k) y.1 y.2
    (readWord (schedule (F k) (D k)) (.read 0) req) tab.main tab.bind ⟨tab.first,tab.challenge⟩
    (tick k w) htick
  have hn : word (partyReply (F k) (D k)) none = List.replicate (partyReply (F k) (D k)).width false :=
    word_option_none _
  cases m with
  | nil => rw [senderRoutedSchedule]; simp only [List.headD_nil,Bool.false_eq_true,ite_false]; rw [← hn]; rfl
  | cons b req =>
    cases b
    · rw [senderRoutedSchedule]; simp only [List.headD_cons,Bool.false_eq_true,ite_false]; rw [← hn]; rfl
    · simp only [senderRoutedSchedule,List.headD_cons,ite_true,List.drop_succ_cons,List.drop_zero,senderSchedule]
      have he := hstep req
      change senderScheduleWord (T r.secParam) (D r.secParam) (tick r.secParam w)
        (word (senderCode D T r.secParam) (senderLocal (senderCode D T) d r.secParam w))
        (word (schedule (F r.secParam) (D r.secParam))
          (readWord (schedule (F r.secParam) (D r.secParam)) (.read 0) req)) = _ at he
      rw [he]
      rfl

end QromOT.BatchOT.Global.CertifiedProfile
