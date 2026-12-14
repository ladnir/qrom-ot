import QromOT.Efficiency.Sender.ControlIdeal
import QromOT.Efficiency.Simulator.Sender.DecisionPorts

/-! # Final delivery from the simulator's extracted pairs -/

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
open HonestQPTReadWord
open HonestQPTField (Crypto)
open HonestQPTFirst (LocalWidths)
open QromOT.BatchOTq.Sender CorruptSender

variable (T : ∀ k, TapeFields (F k)) (R : ReadFields F sid) (A : HonestQPTField.Algebra F D)
  (B : Crypto F D T)


def payload (j cap : ℕ) (st fin y : Word) := do
  let u := fin.take (choice (F j)).width
  let dz := fin.drop (choice (F j)).width
  let z := dz.take (F j).labCode.width
  let star := dz.drop (F j).labCode.width
  let msgs ← senderPayloadWord sid R A B (PassiveQPT.fetchMain D sid external) j z star u
    (y.take (F j).outSaltCode.width) (y.drop (F j).outSaltCode.width)
  let _ ← networkWord D sid external (sendReq (D j) msgs) cap (fun _ => ())
  let _ ← networkWord D sid external [true,false,true,false] cap (fun _ => ())
  return done (T j) (D j) st

set_option maxHeartbeats 450000 in
theorem payload_lift (W : WidthFields F T D H tl) (w : FieldWidths F D T) (wa : LocalWidths F)
    {cap : X → ℕ} {fin y : X → Word}
    (hk : ComputableInPolyTime k e encUnary) (hc : ComputableInPolyTime cap e encUnary)
    (hs : ComputableInPolyTime s e encBits) (hf : ComputableInPolyTime fin e encBits)
    (hy : ComputableInPolyTime y e encBits) :
    IsOraclePPTOn e encBits (fun x => payload D sid external T R A B (k x) (cap x) (s x) (fin x) (y x)) := by
  let hu := (choiceWidth W).comp hk
  let dz := bitsDropWithInput hf hu
  let h₀ := senderPayloadWord_lift sid R A B w wa (PassiveQPT.fetchMain D sid external)
    (sender_fetchMain_ppt D sid external R) hk (bitsTakeWithInput dz (W.label.comp hk))
    (bitsDropWithInput dz (W.label.comp hk)) (bitsTakeWithInput hf hu)
    (bitsTakeWithInput hy (W.outSalt.comp hk)) (bitsDropWithInput hy (W.outSalt.comp hk))
  unfold payload
  refine IsOraclePPTOn.bind_with h₀ ?_
  let p := ComputableInPolyTime.fst e encBits
  let q := ComputableInPolyTime.fst (encProd e encBits) encUnit
  let r := ComputableInPolyTime.fst (encProd (encProd e encBits) encUnit) encUnit
  have h₁ := networkWord_ppt D sid external encUnit _ _ _
    (sendReq_lift D W (hk.comp p) (ComputableInPolyTime.snd _ _)) (hc.comp p) (const ())
  refine IsOraclePPTOn.bind_with h₁ ?_
  have h₂ := networkWord_ppt D sid external encUnit _ _ _
    (const [true,false,true,false]) (hc.comp (p.comp q)) (const ())
  refine IsOraclePPTOn.bind_with h₂ ?_
  exact ((done_lift W hk hs).comp (p.comp (q.comp r))).isOraclePPTOn

theorem payload_exact [∀ k, Nonempty (F k).OutSeed]
    (j : ℕ) (pos : WirePos (ReceiverRuntime.W (F j) Sid)) (cap : ℕ)
    (hp : ∀ i : ReceiverRuntime.Reg (F j) Sid, pos (.inl i) = i.val)
    (d : Defaults (F j)) (hd : d.table = R.fallback j) (cfg : SimConfig (F j))
    (m : SenderRuntime.Memory (F j)) (f : SimFin (F j)) (Y : (F j).Flight6)
    (h : m.phase = .waiting f) :
    payload D sid external T R A B j cap (state (T j) (D j) m) (word (simFin (F j)) f)
      (word (flight6 (F j) (D j)) Y) =
      result (T j) (D j) <$> lower D sid external j pos cap (senderRecv d sid cfg m (.payload Y)) := by
  have h₀ := senderPayloadWord_lower sid R A B j d hd ((imported D sid external).atParam j)
    (importedLend D sid external j) pos cap (PassiveQPT.fetchMain D sid external)
    (sender_fetchMain_exact D sid external j pos cap hp) f Y
  simp only [payload,simFin,word_transfer,Equiv.coe_fn_mk,word_prod,flight6,front,rest]
  rw [h₀,bind_map_left]
  simp only [senderPairs,lowerSender_bind,lowerSender_pure,bind_assoc,pure_bind,senderRecv,h,lower,map_bind,map_pure]
  apply bind_congr
  intro t
  rw [send_unit D sid external j pos cap,bind_map_left,
    deliver_unit D sid external j pos cap,bind_map_left,done_exact]

end QromOT.BatchOT.Global.CertifiedSenderControl
