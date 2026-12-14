import QromOT.Efficiency.Sender.ControlIdeal

/-! # Receiver readiness and the success and abort branches -/

noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1300000
namespace QromOT.BatchOT.Global.CertifiedSenderControl

open Cslib Cslib.Quantum Cslib.Probability Cslib.Crypto.Protocols.UC Cslib.Crypto.Protocols.UC.Quantum
open QromOT.BatchOT QromOT.BatchOTq Compact Receiver.Rows CertifiedNetworkPorts CertifiedNetworkCodecs
open HonestQPTFrame HonestQPTState CertifiedPartyUniform SimQPT SimQPTExplicit
open Turing.MultiTapeTM ComputableInPolyTime
open CertifiedFixedCodec.PassiveSchedule (noMessage noMessage_exact)
open CertifiedFixedCodec (word_transfer)

variable {P : Params} {F : ℕ → Params} {D : ∀ k, Fields (F k)} {T : ∀ k, TapeFields (F k)}
  {H : ∀ k, RowHiding (F k)} {tl : ∀ k, BitCode (H k).Tail}
  {X : Type} {e : X ↪ Word} {k : X → ℕ} {s : X → Word}

variable {Sid : Type} [Session Sid] (D : ∀ k, Fields (F k)) (sid : Sid)
  {AQ AR : ℕ → Type} {LA : (k : ℕ) → ℕ → AQ k → Type}
  (external : Computational.Presentation (fun k => LA k k) (fun k => netSpec (AQ k) (AR k)))

open QromOT.BatchOTq.Sender CorruptSender

abbrev Program := FunctionOracleComp (DeviceOperation ⊕ (imported D sid external).Channel) Word

abbrev Decide := ℕ → ℕ → Word → Word → Word → Program D sid external
abbrev First := ℕ → ℕ → Word → Word → Word → Word → Program D sid external

variable (T : ∀ k, TapeFields (F k))

def idle (D : Fields P) (st : Word) := noMessage D ++ st

theorem idle_exact (T : TapeFields P) (D : Fields P) (m : SenderRuntime.Memory P) :
    idle D (state T D m) = result T D (none,m) := by
  rw [idle,noMessage_exact,result,word_prod]

variable (draw : Decide D sid external)

abbrev DrawPPT :=
  IsOraclePPTOn (encProd encUnary (encProd encUnary (encProd encBits (encProd encBits encBits)))) encBits
    (fun p : ℕ × ℕ × Word × Word × Word => draw p.1 p.2.1 p.2.2.1 p.2.2.2.1 p.2.2.2.2)

abbrev DrawExact [∀ k, Nonempty (F k).OutSeed] (d : ∀ k, Defaults (F k)) (cfg : ∀ k, SimConfig (F k)) :=
  ∀ (j cap : ℕ) (pos : WirePos (ReceiverRuntime.W (F j) Sid)),
    (∀ i : ReceiverRuntime.Reg (F j) Sid, pos (.inl i) = i.val) →
    ∀ (dig : BitVec (F j).wb) (keys : (F j).Row × ZMod 2 → (F j).KeyCoins) (f : (F j).Flight4),
      draw j cap (word (digestCode (F j)) dig) (word (keyTape (F j) (T j)) keys) (word (flight4 (F j) (D j)) f) =
        word (returned (F j) (D j)) <$> lower D sid external j pos cap
          (senderDraw (d j) sid (cfg j) dig (Function.curry keys) f)

def respond (j cap : ℕ) (st dig f : Word) : Program D sid external := do
  let ready ← networkWord D sid external [true,false,false,false] cap (routedReady false)
  if ready then
    let r ← draw j cap dig (keysAt (T j) st) f
    if r.headD false then return finish (T j) (D j) st r
    let _ ← networkWord D sid external [true,false,false,true] cap (fun _ => ())
    return done (T j) (D j) st
  return idle (D j) st

theorem respond_exact [∀ k, Nonempty (F k).OutSeed]
    (d : ∀ k, Defaults (F k)) (cfg : ∀ k, SimConfig (F k))
    (he : DrawExact D sid external T draw d cfg)
    (j : ℕ) (pos : WirePos (ReceiverRuntime.W (F j) Sid)) (cap : ℕ)
    (hp : ∀ i : ReceiverRuntime.Reg (F j) Sid, pos (.inl i) = i.val)
    (m : SenderRuntime.Memory (F j)) (dig : BitVec (F j).wb) (f : (F j).Flight4)
    (h : m.phase = .checking dig) :
    respond D sid external T draw j cap (state (T j) (D j) m)
      (word (digestCode (F j)) dig) (word (flight4 (F j) (D j)) f) =
    result (T j) (D j) <$> lower D sid external j pos cap
      (senderRecv (d j) sid (cfg j) m (.response f)) := by
  rw [respond,← sender_readiness_word D sid external j pos cap,bind_map_left]
  simp only [lower,senderRecv,h,lowerSender_bind,map_bind]
  apply bind_congr
  intro status
  split
  · rw [(getState (T j) (D j) m).2.1,he j cap pos hp,bind_map_left,lowerSender_bind,map_bind]
    apply bind_congr
    rintro (_ | ⟨a,fin⟩)
    · have hn : (word (returned (F j) (D j)) none).headD false = false := by
        rw [returned,word_none]
        simp [tag]
      rw [hn,ite_eq_right (by decide),abort_unit D sid external j pos cap,bind_map_left]
      simp only [lower,map_bind,lowerSender_bind,lowerSender_pure,map_pure,done_exact]
    · have hy : (word (returned (F j) (D j)) (some (a,fin))).headD false = true := by
        rw [returned,word_some]
        simp [tag]
      rw [hy,ite_eq_left rfl,finish_exact]
      simp only [lowerSender_pure,map_pure]
  · simp only [idle_exact,lowerSender_pure,map_pure]

end QromOT.BatchOT.Global.CertifiedSenderControl
