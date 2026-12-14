import EchoOT.BatchOT.Global.M6SimQPTExplicitReceiverRead
import EchoOT.BatchOT.Global.M6HonestQPTReadBatch

/-! # Physical word transcripts for the explicit simulator's adaptive reads -/

noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1000000
namespace EchoOT.BatchOT.Global.M6SimQPTExplicit

open Cslib Cslib.Quantum Cslib.Probability Cslib.Crypto.Protocols.UC Cslib.Crypto.Protocols.UC.Quantum
open EchoOT.BatchOTq Compact SessionRouting M6SimQPT M6NetworkPorts M6NetworkCodecs
open M6HonestQPTRecord M6HonestQPTSparse M6HonestQPTReadWord
open Turing.MultiTapeTM ComputableInPolyTime DepWordInterface

variable {Sid : Type} [Session Sid] {F : ℕ → Params} (D : ∀ k, Fields (F k)) (sid : Sid)
  {AQ AR : ℕ → Type} {LA : (k : ℕ) → ℕ → AQ k → Type}
  (external : Computational.Presentation (fun k => LA k k) (fun k => netSpec (AQ k) (AR k)))
  (R : ReadFields F sid)

def receiverEntry (k : ℕ) (key raw : List Bool) : List Bool :=
  let aw := GlobalLayout.addressBits (F k) Sid
  let bw := GlobalLayout.answerBits (F k)
  let vw := (F k).w
  checkedRecord aw vw bw key (R.fallbackWord k key) raw [] (R.valid k key raw)

def receiverEntryRead (k : ℕ) (key : List Bool) (_ : List (List Bool)) :
    FunctionOracleComp (DeviceOperation ⊕ (imported D sid external).Channel) (List Bool) :=
  receiverEntry sid R k key <$> receiverReadWord D sid external (GlobalLayout.addressBits (F k) Sid)
    (GlobalLayout.answerBits (F k)) (F k).w key

theorem receiver_entry_exact (k : ℕ) (x : (F k).Addr) (raw : Fin (F k).w → Bool) :
    receiverEntry sid R k (keyWord sid x) (List.ofFn raw) =
      entry sid ⟨x, (Function.partialInv (mainEnc (F k) x) raw).getD (R.fallback k x)⟩ := by
  unfold receiverEntry
  rw [R.fallback_exact,R.valid_exact]
  exact checkedRecord_exact sid (R.fallback k) x [] raw

theorem receiver_entry_read_exact (k : ℕ) (d : Defaults (F k)) (hd : R.fallback k = d.table)
    (x : (F k).Addr) (pos : WirePos (ReceiverRuntime.W (F k) Sid)) (limit : ℕ)
    (hp : ∀ j : ReceiverRuntime.Reg (F k) Sid, pos (.inl j) = j.val)
    (t : List (Entry (F k))) :
    receiverEntryRead D sid external R k (keyWord sid x) (t.map (entry sid)) =
      (fun v => entry sid ⟨x,v⟩) <$> lowerRuntime sid ((imported D sid external).atParam k)
        (importedLend D sid external k) pos limit (readMain d sid x) := by
  unfold receiverEntryRead readMain
  erw [← receiver_read_word_exact D sid external k .main (code (F k).Addr x) pos limit hp]
  rw [lowerRuntime_bind,Functor.map_map]
  simp only [lowerRuntime_pure,bind_pure_comp,Functor.map_map]
  exact congrArg (fun f => f <$> lowerRuntime sid ((imported D sid external).atParam k)
    (importedLend D sid external k) pos limit (ReceiverRuntime.readNative sid .main (code (F k).Addr x)))
    (funext fun y => by erw [receiver_entry_exact sid R k x y,hd])

theorem receiver_entry_read_bound (k : ℕ) (key : List Bool) (t : List (List Bool)) (r : List Bool)
    (hr : r ∈ OracleComp.support (receiverEntryRead D sid external R k key t)) :
    r.length ≤ GlobalLayout.addressBits (F k) Sid + GlobalLayout.answerBits (F k) := by
  obtain ⟨u, _, rfl⟩ := OracleComp.mem_supportWith_map_iff.mp hr
  exact checkedRecord_bound _ _ _ _ _ _ _ _ (Nat.le_max_left _ _)

theorem receiverEntry_ppt {X : Type} {i : X ↪ List Bool} {k : X → ℕ} {key raw : X → List Bool}
    (hk : ComputableInPolyTime k i encUnary)
    (hx : ComputableInPolyTime key i encBits) (hr : ComputableInPolyTime raw i encBits) :
    ComputableInPolyTime (fun x => receiverEntry sid R (k x) (key x) (raw x)) i encBits :=
  checkedRecord_lift (R.addressWidth.comp hk) (R.nativeWidth.comp hk) (R.answerWidth.comp hk)
    hx (R.fallback_ppt.comp (hk.prod hx)) hr (const []) (R.valid_ppt.comp (hk.prod (hx.prod hr)))

theorem receiverEntryMap_ppt {X : Type} {i : X ↪ List Bool} {k : X → ℕ} {key : X → List Bool}
    (hk : ComputableInPolyTime k i encUnary) (hx : ComputableInPolyTime key i encBits) :
    IsOraclePPTOn (Operation := DeviceOperation ⊕ (imported D sid external).Channel) i encBits
      (fun x => receiverEntry sid R (k x) (key x) <$> receiverReadWord D sid external
        (GlobalLayout.addressBits (F (k x)) Sid) (GlobalLayout.answerBits (F (k x))) (F (k x)).w (key x)) :=
  (receiver_read_word_ppt D sid external (R.addressWidth.comp hk) (R.answerWidth.comp hk)
    (R.nativeWidth.comp hk) hx).map_with (f := fun x w => receiverEntry sid R (k x) (key x) w)
      (receiverEntry_ppt sid R (hk.comp (fst i encBits)) (hx.comp (fst i encBits)) (snd i encBits))

theorem receiver_entry_read_ppt {X : Type} {i : X ↪ List Bool} {k : X → ℕ}
    (hk : ComputableInPolyTime k i encUnary) :
    IsOraclePPTOn (Operation := DeviceOperation ⊕ (imported D sid external).Channel)
      (encProd i (encProd encBits (encList encBits))) encBits
      (fun x : X × List Bool × List (List Bool) => receiverEntryRead D sid external R (k x.1) x.2.1 x.2.2) := by
  let E := encProd i (encProd encBits (encList encBits))
  have hpar : ComputableInPolyTime (fun x : X × List Bool × List (List Bool) => k x.1) E encUnary :=
    hk.comp (fst _ _)
  have hkey : ComputableInPolyTime (fun x : X × List Bool × List (List Bool) => x.2.1) E encBits :=
    (fst _ _).comp (snd _ _)
  exact receiverEntryMap_ppt D sid external R hpar hkey
theorem receiver_batch_exact (k : ℕ) (d : Defaults (F k)) (hd : R.fallback k = d.table)
    (pos : WirePos (ReceiverRuntime.W (F k) Sid)) (limit : ℕ)
    (hp : ∀ j : ReceiverRuntime.Reg (F k) Sid, pos (.inl j) = j.val)
    (xs : List (F k).Addr) (t : List (Entry (F k))) :
    sparseStage (fun _ : Unit => xs.map (keyWord sid)) (fun _ => t.map (entry sid))
      (fun _ => receiverEntryRead D sid external R k) () =
      List.map (entry sid) <$> readTape (fun x => lowerRuntime sid ((imported D sid external).atParam k)
        (importedLend D sid external k) pos limit (readMain d sid x)) xs t := by
  unfold sparseStage
  rw [List.length_map]
  exact wordLoop_eq_typed () _ (keyWord sid) (entry sid) _
    (fun x trace => receiver_entry_read_exact D sid external R k d hd x pos limit hp trace) xs t

theorem receiver_batch_ppt {X : Type} {i : X ↪ List Bool} {k : X → ℕ}
    (hk : ComputableInPolyTime k i encUnary) {addrs initial : X → List (List Bool)}
    (ha : ComputableInPolyTime addrs i (encList encBits)) (hi : ComputableInPolyTime initial i (encList encBits)) :
    IsOraclePPTOn (Operation := DeviceOperation ⊕ (imported D sid external).Channel) i (encList encBits)
      (sparseStage addrs initial (fun x => receiverEntryRead D sid external R (k x))) :=
  wordLoop_ppt _ ha hi (receiver_entry_read_ppt D sid external R hk) _
    (unary_add' (R.addressWidth.comp hk) (R.answerWidth.comp hk)).polyBounded
    (fun a key t r hr => receiver_entry_read_bound D sid external R (k a) key t r hr)

end EchoOT.BatchOT.Global.M6SimQPTExplicit
