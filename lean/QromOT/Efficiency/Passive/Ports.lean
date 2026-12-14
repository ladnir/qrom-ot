import QromOT.Efficiency.Passive.Interp
/-! # The four passive oracle reads on physical wires -/

noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1800000
namespace QromOT.BatchOT.Global.PassiveQPT

open Cslib Cslib.Quantum Cslib.Probability Cslib.Crypto.Protocols.UC Cslib.Crypto.Protocols.UC.Quantum
open QromOT.BatchOT QromOT.BatchOTq Compact SessionRouting ReceiverPhysicalTrigger
open PassiveQPTAdvance SimQPTExplicit SimQPT CertifiedNetworkPorts CertifiedNetworkCodecs
open CertifiedSimLower BasisGates ReceiverHonestProgram
open Turing.MultiTapeTM ComputableInPolyTime
open HonestQPTReadWord HonestQPTRecord HonestQPTFrame

variable {Sid : Type} [Session Sid] {F : ℕ → Params} (D : ∀ k, Fields (F k)) (sid : Sid)
  {AQ AR : ℕ → Type} {LA : (k : ℕ) → ℕ → AQ k → Type}
  (external : Computational.Presentation (fun k => LA k k) (fun k => netSpec (AQ k) (AR k)))

open HonestQPTAddrWord CertifiedPartyUniform HonestQPTSparse

def fetchMain (k : ℕ) (key : List Bool) :=
  receiverReadWord D sid external (GlobalLayout.addressBits (F k) Sid)
    (GlobalLayout.answerBits (F k)) (F k).w key

def digestRead (k : ℕ) (h : HashPort) (x : List Bool) :=
  receiverReadWord D sid external (GlobalLayout.addressBits (F k) Sid)
    (GlobalLayout.answerBits (F k)) (F k).wb (place sid h (GlobalLayout.addressBits (F k) Sid) x)

def seedRead (k : ℕ) (seed : (F k).Seed) (d h : List Bool) :=
  (fun b => word (F k).seedCode (readWord (F k).seedCode seed b)) <$>
    receiverReadWord D sid external (GlobalLayout.addressBits (F k) Sid)
      (GlobalLayout.answerBits (F k)) (F k).seedCode.width
      (place sid .challenge (GlobalLayout.addressBits (F k) Sid) (d ++ h))

variable (k : ℕ) (pos : WirePos (ReceiverRuntime.W (F k) Sid)) (cap : ℕ)
    (hp : ∀ j : ReceiverRuntime.Reg (F k) Sid, pos (.inl j) = j.val)
include hp

theorem fetchMain_exact (x : (F k).Addr) :
    fetchMain D sid external k (keyWord sid x) =
      List.ofFn <$> interp D sid external k pos cap (.inl ⟨.main,code (F k).Addr x⟩) := by
  rw [interp_read,receiver_read_word_exact D sid external k _ _ pos cap hp]
  rfl

theorem bindRead_exact (x : (F k).Packet) :
    digestRead D sid external k .bind (word (packetCode (F k)) x) =
    word (digestCode (F k)) <$> ProbOracleComp.simulate (interp D sid external k pos cap)
      (ReceiverHonestProgram.binding x) := by
  have he := place_exact (P := F k) sid .bind (code (F k).Packet x)
  change place sid .bind _ (word (packetCode (F k)) x) = _ at he
  simp only [digestRead,he,ReceiverHonestProgram.binding,bind_pure_comp,ReceiverHonestProgram.get,
    ProbOracleComp.simulate_map,ProbOracleComp.simulate_query,interp_read]
  have hx := receiver_read_bind_word sid ((imported D sid external).atParam k) (importedLend D sid external k) pos cap x
  simp only [ReceiverRuntime.readBind,lowerRuntime_map] at hx
  exact (receiver_read_word_exact D sid external k .bind (code (F k).Packet x) pos cap hp).symm.trans hx.symm

theorem firstRead_exact (x : (F k).Flight1) :
    digestRead D sid external k .first (word (flight1Code (F k)) x) =
    word (digestCode (F k)) <$> ProbOracleComp.simulate (interp D sid external k pos cap)
      (ReceiverHonestProgram.first x) := by
  have he := place_exact (P := F k) sid .first (code (F k).Flight1 x)
  change place sid .first _ (word (flight1Code (F k)) x) = _ at he
  simp only [digestRead,he,ReceiverHonestProgram.first,bind_pure_comp,ReceiverHonestProgram.get,
    ProbOracleComp.simulate_map,ProbOracleComp.simulate_query,interp_read]
  have hx := receiver_read_first_word sid ((imported D sid external).atParam k) (importedLend D sid external k) pos cap x
  simp only [ReceiverRuntime.readFirst,lowerRuntime_map] at hx
  exact (receiver_read_word_exact D sid external k .first (code (F k).Flight1 x) pos cap hp).symm.trans hx.symm

theorem seedRead_exact (seed : (F k).Seed) (d h : BitVec (F k).wb) :
    seedRead D sid external k seed (word (digestCode (F k)) d) (word (digestCode (F k)) h) =
    (fun b => word (F k).seedCode ((decode (F k).Seed b).getD seed)) <$>
      ProbOracleComp.simulate (interp D sid external k pos cap)
        (ReceiverHonestProgram.get .challenge (code (FS.Digests (F k)) (d,h))) := by
  have he := place_exact (P := F k) sid .challenge (code (FS.Digests (F k)) (d,h))
  change place sid .challenge _ (word (digestsCode (F k).wb) (d,h)) = _ at he
  unfold digestsCode at he
  rw [CertifiedPartyUniform.word_prod] at he
  have hr := receiver_read_word_exact D sid external k .challenge (code (FS.Digests (F k)) (d,h)) pos cap hp
  change _ = receiverReadWord D sid external _ _ (F k).seedCode.width _ at hr
  simp only [seedRead,he,ReceiverHonestProgram.get,ProbOracleComp.simulate_query,interp_read,← hr,
    Functor.map_map]
  apply congrArg (fun f => f <$> _)
  funext b
  simp only [readWord_ofFn]
  rfl

end QromOT.BatchOT.Global.PassiveQPT
