import EchoOT.BatchOT.Global.M6SimQPTSenderDecisionLabels
import EchoOT.BatchOT.Global.M6SimQPTSenderDecisionPorts

/-! Encoded public-key generation from the sender's ordered setup-row reads. -/
namespace EchoOT.BatchOT.Global.M6SimQPTExplicit
open Cslib Cslib.Crypto.Protocols.UC.Quantum
open EchoOT.BatchOTq Compact M6NetworkCodecs M6NetworkPorts M6HonestQPTState M6HonestQPTField
open M6HonestQPTReadWord M6HonestQPTRecord M6HonestQPTSparse M6HonestQPTAddrWord M6HonestQPTOrder
open M6HonestQPTFirst
open M6HonestQPTFrame (FieldWidths)
open Turing.MultiTapeTM ComputableInPolyTime

variable {F : ℕ → Params} {D : ∀ k, Fields (F k)} {T : ∀ k, TapeFields (F k)} {Sid : Type} [Session Sid]

def senderKeyAddresses (sid : Sid) (k : ℕ) : List Word :=
  physicalBatch sid (GlobalLayout.addressBits (F k) Sid)
    ((List.range (Fintype.card (F k).Row)).map (setupAddr (F k)))

theorem senderKeyAddresses_exact (sid : Sid) (k : ℕ) :
    senderKeyAddresses (F := F) sid k = (readOrder (SimSender.firstSetup (P := F k))).map (keyWord sid) := by
  let xs := (List.finRange (Fintype.card (F k).Row)).map (fun i => (⟨.setupRow,(F k).rowEnum.symm i⟩ : (F k).Addr))
  have hx : xs.toFinset = SimSender.firstSetup (P := F k) := by
    ext a
    simp only [xs,SimSender.firstSetup,List.mem_toFinset,List.mem_map,List.mem_finRange,true_and,
      Finset.mem_image,Finset.mem_univ]
    constructor
    · rintro ⟨i,rfl⟩
      exact ⟨(F k).rowEnum.symm i,rfl⟩
    · rintro ⟨i,rfl⟩
      exact ⟨(F k).rowEnum i,by simp⟩
  rw [senderKeyAddresses,← hx,← physicalBatch_exact]
  congr 1
  simp only [xs,List.map_range_eq_ofFn,List.finRange,List.map_ofFn]
  congr 1
  funext j
  have hj := setupAddr_exact (F k) ((F k).rowEnum.symm j)
  simpa only [Function.comp_apply,Equiv.apply_symm_apply] using hj

theorem senderKeyAddresses_ppt (sid : Sid) (R : ReadFields F sid) (w : FieldWidths F D T)
    (wa : LocalWidths F) :
    ComputableInPolyTime (senderKeyAddresses (F := F) sid) encUnary (encList encBits) := by
  let p := fst encUnary encUnary
  exact physicalBatch_lift sid R.addressWidth
    (mapWithInput (ComputableInPolyTime.range.comp w.rows) (setupAddr_lift w wa p (snd encUnary encUnary)))

def senderKeyRow (sid : Sid) (R : ReadFields F sid) (B : Crypto F D T)
    (k j : ℕ) (keys : Word) (hist : List Word) : Word :=
  let setup := readLocal sid R k hist (setupAddr (F k) j)
  B.pubKey.run (k,setup,decisionKey (T := T) k j keys [false]) ++
  B.pubKey.run (k,setup,decisionKey (T := T) k j keys [true])

theorem senderKeyRow_lift (sid : Sid) (R : ReadFields F sid) (B : Crypto F D T)
    (w : FieldWidths F D T) (wa : LocalWidths F)
    {X : Type} {i : X ↪ Word} {k j : X → ℕ} {keys : X → Word} {hist : X → List Word}
    (hk : ComputableInPolyTime k i encUnary) (hj : ComputableInPolyTime j i encUnary)
    (hc : ComputableInPolyTime keys i encBits) (hh : ComputableInPolyTime hist i (encList encBits)) :
    ComputableInPolyTime (fun x => senderKeyRow sid R B (k x) (j x) (keys x) (hist x)) i encBits := by
  have h := readLocal_lift sid R hk hh (setupAddr_lift w wa hk hj)
  exact bitsAppend (B.pubKey.ppt.comp (hk.prod (h.prod (decisionKey_lift w hk hj hc (const [false])))))
    (B.pubKey.ppt.comp (hk.prod (h.prod (decisionKey_lift w hk hj hc (const [true])))))

end EchoOT.BatchOT.Global.M6SimQPTExplicit
