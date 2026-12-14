import EchoOT.BatchOT.Global.M6SimQPTExplicitCorrectionRows
import EchoOT.BatchOT.Global.M6SimQPTAddresses
import EchoOT.BatchOT.Global.M6HonestQPTSenderPacket

/-! # Strict sparse payload construction for the simulator's correction activation -/

noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1000000
namespace EchoOT.BatchOT.Global.M6SimQPTExplicit

open Cslib Cslib.Quantum Cslib.Probability Cslib.Crypto.Protocols.UC Cslib.Crypto.Protocols.UC.Quantum
open EchoOT.BatchOTq Compact Receiver.Sim M6NetworkCodecs M6NetworkPorts M6SimQPT M6HonestQPTAddrWord
open M6HonestQPTReadWord M6HonestQPTField M6HonestQPTOrder
open M6HonestQPTFirst (LocalWidths)
open M6HonestQPTFrame (FieldWidths)
open M6HonestQPTState (TapeFields rows)
open M6HonestQPTRecord (entry keyWord)
open M6PartyUniform (word_prod)
open M6HonestQPTSparse (table Entry)
open Turing.MultiTapeTM ComputableInPolyTime DepWordInterface

variable {Sid : Type} [Session Sid] {F : ℕ → Params} {T : ∀ k, TapeFields (F k)}
  (D : ∀ k, Fields (F k)) (sid : Sid)
  {AQ AR : ℕ → Type} {LA : (k : ℕ) → ℕ → AQ k → Type}
  (external : Computational.Presentation (fun k => LA k k) (fun k => netSpec (AQ k) (AR k)))
  (R : ReadFields F sid) (A : Algebra F D) (B : Crypto F D T)

def correctionAddresses (k : ℕ) (seed labels salt : List Bool) : List (List Bool) :=
  physicalBatch sid (GlobalLayout.addressBits (F k) Sid)
    ((List.range (F k).n).map fun j => correctionAddress A B k j seed labels salt)

theorem correctionAddresses_exact (k : ℕ) (r : (F k).Row → (F k).L) (ζ : (F k).OutSalt)
    (f : (F k).Flight5) :
    correctionAddresses D sid A B k (word (D k).outSeed f.1) (word (rows (F k) (F k).labCode) r)
      (word (F k).outSaltCode ζ) = (readOrder (receiverOutCells r ζ f)).map (keyWord sid) := by
  unfold correctionAddresses
  rw [M6HonestQPTSender.range_map,← correctionReads_eq r ζ f,← physicalBatch_exact sid]
  congr 1
  simp only [correctionReads,List.map_map,Function.comp_def]
  apply List.map_congr_left
  intro j _
  exact correctionAddress_exact A B k j r ζ f

def correctionPayloadWord (k : ℕ) (seed correction labels salt selected other : List Bool) :
    FunctionOracleComp (DeviceOperation ⊕ (imported D sid external).Channel) (List Bool) := do
  let addr := correctionAddresses D sid A B k seed labels salt
  let u ← sparseStage (fun _ : Unit => addr) (fun _ => []) (fun _ => receiverEntryRead D sid external R k) ()
  pure (salt ++ ((List.range (F k).n).map fun j =>
    correctionPair sid R A B k j seed correction labels salt selected other u).flatten)

theorem correctionPayloadWord_exact (k : ℕ) (d : Defaults (F k)) (hd : R.fallback k = d.table)
    (pos : WirePos (ReceiverRuntime.W (F k) Sid)) (limit : ℕ)
    (hp : ∀ j : ReceiverRuntime.Reg (F k) Sid, pos (.inl j) = j.val)
    (r : (F k).Row → (F k).L) (ζ : (F k).OutSalt) (f : (F k).Flight5) (v o : (F k).Output) :
    correctionPayloadWord D sid external R A B k (word (D k).outSeed f.1) (word (choice (F k)) f.2)
      (word (rows (F k) (F k).labCode) r) (word (F k).outSaltCode ζ) (word (output (F k) (D k)) v)
      (word (output (F k) (D k)) o) =
      (fun t : List (Entry (F k)) => word (flight6 (F k) (D k)) (ζ,simF6 r ζ (table d.table t) f o v)) <$>
        readTape (fun x => lowerRuntime sid ((imported D sid external).atParam k) (importedLend D sid external k)
          pos limit (readMain d sid x)) (readOrder (receiverOutCells r ζ f)) [] := by
  unfold correctionPayloadWord
  dsimp only
  simp only [correctionAddresses_exact,show ([] : List (List Bool)) = ([] : List (Entry (F k))).map (entry sid) from rfl]
  rw [receiver_batch_exact D sid external R k d hd pos limit hp, bind_map_left,map_eq_pure_bind]
  apply bind_congr
  intro t
  apply congrArg pure
  rw [M6HonestQPTSender.range_map,flight6,word_prod]
  congr 1
  change _ = word ((both (D k).message).pi (F k).n) (simF6 r ζ (table d.table t) f o v)
  rw [packed_vector (both (D k).message) (simF6 r ζ (table d.table t) f o v)]
  congr 1
  apply List.map_congr_left
  intro j _
  simpa only [hd] using correctionPair_exact sid R A B k j r ζ f v o t

variable {X : Type} {i : X ↪ List Bool} {k : X → ℕ} {seed correction labels salt selected other : X → List Bool}

theorem correctionAddresses_ppt (w : FieldWidths F D T) (wa : LocalWidths F)
    (width : ComputableInPolyTime (fun j => GlobalLayout.addressBits (F j) Sid) encUnary encUnary)
    (hk : ComputableInPolyTime k i encUnary) (hs : ComputableInPolyTime seed i encBits)
    (hl : ComputableInPolyTime labels i encBits) (he : ComputableInPolyTime salt i encBits) :
    ComputableInPolyTime (fun x => correctionAddresses D sid A B (k x) (seed x) (labels x) (salt x))
      i (encList encBits) := by
  let p := fst i encUnary
  let j := snd i encUnary
  exact physicalBatch_lift sid (width.comp hk)
    (mapWithInput (ComputableInPolyTime.range.comp (w.n.comp hk))
      (f := fun x j => correctionAddress A B (k x) j (seed x) (labels x) (salt x))
      (correctionAddress_ppt A B w wa (hk.comp p) j (hs.comp p) (hl.comp p) (he.comp p)))

theorem correctionPayloadWord_ppt (w : FieldWidths F D T) (wa : LocalWidths F)
    (hk : ComputableInPolyTime k i encUnary) (hs : ComputableInPolyTime seed i encBits)
    (hc : ComputableInPolyTime correction i encBits) (hl : ComputableInPolyTime labels i encBits)
    (he : ComputableInPolyTime salt i encBits) (hv : ComputableInPolyTime selected i encBits)
    (ho : ComputableInPolyTime other i encBits) :
    IsOraclePPTOn (Operation := DeviceOperation ⊕ (imported D sid external).Channel) i encBits
      (fun x => correctionPayloadWord D sid external R A B (k x) (seed x) (correction x) (labels x)
        (salt x) (selected x) (other x)) := by
  let ENC := encList encBits
  let p := fst i ENC
  let l := snd i ENC
  let root := p.comp (fst (encProd i ENC) encUnary)
  let j := snd (encProd i ENC) encUnary
  let t := l.comp (fst (encProd i ENC) encUnary)
  have hRead := receiver_batch_ppt D sid external R hk (correctionAddresses_ppt D sid A B w wa
    R.addressWidth hk hs hl he) (const [])
  have hPairs := bitsFlatten (mapWithInput (ComputableInPolyTime.range.comp (w.n.comp (hk.comp p)))
    (f := fun x j => correctionPair sid R A B (k x.1) j (seed x.1) (correction x.1)
      (labels x.1) (salt x.1) (selected x.1) (other x.1) x.2)
    (correctionPair_ppt sid R A B (k := fun x : (X × List (List Bool)) × ℕ => k x.1.1) w wa (hk.comp root) j (hs.comp root) (hc.comp root) (hl.comp root)
      (he.comp root) (hv.comp root) (ho.comp root) t))
  let finish (x : X) (u : List (List Bool)) := salt x ++ ((List.range (F (k x)).n).map fun j =>
    correctionPair sid R A B (k x) j (seed x) (correction x) (labels x) (salt x) (selected x) (other x) u).flatten
  exact (hRead.map_with (f := finish) (bitsAppend (he.comp p) hPairs)).of_eq
    fun x => by simp only [map_eq_pure_bind,finish,correctionPayloadWord]; rfl

end EchoOT.BatchOT.Global.M6SimQPTExplicit
