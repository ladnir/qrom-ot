import QromOT.Efficiency.Honest.TagCheckFinish

/-! Lower the binding and challenge calls with the explicit seed fallback. -/

noncomputable section
set_option backward.isDefEq.respectTransparency false
namespace QromOT.BatchOT.Global.HonestQPTTags

open Cslib Cslib.Quantum Cslib.Probability Cslib.Crypto.Protocols.UC.Quantum
open QromOT.BatchOT QromOT.BatchOTq CertifiedNetworkPorts CertifiedNetworkCodecs SessionRouting
open HonestQPTField HonestQPTReadWord HonestQPTAddrWord ReceiverHonestProgram
open HonestQPTFrame (FieldWidths FieldValidity)
open Turing.MultiTapeTM ComputableInPolyTime

variable {F : ℕ → Params} {Sid : Type} [Session Sid]
  {D : ∀ k, Fields (F k)} {T : ∀ k, HonestQPTState.TapeFields (F k)}

def bindingWord (P : Params) (sid : Sid) (i : Fin 2) (packet : Word) :
    FunctionOracleComp (DeviceOperation ⊕ Bool) Word :=
  packedRead sid i (GlobalLayout.addressBits P Sid) (GlobalLayout.answerBits P) P.wb
    (place sid .bind (GlobalLayout.addressBits P Sid) packet)

theorem bindingWord_exact {P : Params} (sid : Sid) (i : Fin 2) (limit : ℕ) (packet : P.Packet) :
    bindingWord P sid i (word (packetCode P) packet) =
      VecWord P.wb <$> ProbOracleComp.simulate (rawInterpret P sid i limit) (binding packet) := by
  unfold bindingWord
  have h := place_exact sid .bind (code P.Packet packet)
  change place sid .bind (GlobalLayout.addressBits P Sid) (word (packetCode P) packet) = _ at h
  rw [h]
  have hr := packedRead_exact sid i HashPort.bind (code P.Packet packet) limit
  change _ = packedRead sid i (GlobalLayout.addressBits P Sid) (GlobalLayout.answerBits P) P.wb _ at hr
  rw [← hr]
  simp only [binding,bind_pure_comp,ReceiverHonestProgram.get,ProbOracleComp.simulate_map,
    ProbOracleComp.simulate_query,Functor.map_map]
  congr 1
  funext v
  change List.ofFn v = List.ofFn (bitVecEquiv P.wb ((bitVecEquiv P.wb).symm v))
  rw [Equiv.apply_symm_apply]

def challengeWord (P : Params) (sid : Sid) (i : Fin 2) (seed : P.Seed) (d h : Word) :
    FunctionOracleComp (DeviceOperation ⊕ Bool) Word :=
  (fun x => word P.seedCode (readWord P.seedCode seed x)) <$>
    packedRead sid i (GlobalLayout.addressBits P Sid) (GlobalLayout.answerBits P) P.seedCode.width
      (place sid .challenge (GlobalLayout.addressBits P Sid) (d ++ h))

private theorem seedDecode_word (P : Params) (seed : P.Seed) (v : Word (bits P.Seed)) :
    readWord P.seedCode seed (List.ofFn v) = (decode P.Seed v).getD seed := by
  have h : (List.ofFn v).length = P.seedCode.width := List.length_ofFn
  have he : (fun i : Fin P.seedCode.width => (List.ofFn v)[Fin.cast h.symm i]) = v := by
    funext i
    change (List.ofFn v)[i.val] = v i
    simp only [List.getElem_ofFn]
    rfl
  simp only [readWord,h,dite_true,he]
  rfl

theorem challengeWord_exact {P : Params} (sid : Sid) (i : Fin 2) (limit : ℕ)
    (seed : P.Seed) (d h : BitVec P.wb) :
    challengeWord P sid i seed (VecWord P.wb d) (VecWord P.wb h) =
      (fun y => word P.seedCode ((decode P.Seed y).getD seed)) <$>
        ProbOracleComp.simulate (rawInterpret P sid i limit) (ReceiverHonestProgram.get .challenge (code (FS.Digests P) (d,h))) := by
  unfold challengeWord
  have he := place_exact sid .challenge (code (FS.Digests P) (d,h))
  change place sid .challenge (GlobalLayout.addressBits P Sid) (word (digestsCode P.wb) (d,h)) = _ at he
  unfold digestsCode at he
  rw [CertifiedPartyUniform.word_prod] at he
  rw [he]
  have hr := packedRead_exact sid i HashPort.challenge (code (FS.Digests P) (d,h)) limit
  change _ = packedRead sid i (GlobalLayout.addressBits P Sid) (GlobalLayout.answerBits P) P.seedCode.width _ at hr
  rw [← hr]
  simp only [ReceiverHonestProgram.get,ProbOracleComp.simulate_query,Functor.map_map]
  congr 1
  funext v
  rw [seedDecode_word]

theorem bindingWord_lift (sid : Sid) (i : Fin 2) (R : ReadFields F sid) (w : FieldWidths F D T)
    {α : Type} {input : α ↪ Word} {k : α → ℕ} {packet : α → Word}
    (hk : ComputableInPolyTime k input encUnary) (hp : ComputableInPolyTime packet input encBits) :
    IsOraclePPTOn input encBits (fun a => bindingWord (F (k a)) sid i (packet a)) :=
  packedRead_lift sid i (R.addressWidth.comp hk) (R.answerWidth.comp hk) (w.digest.comp hk)
    (place_lift sid .bind (R.addressWidth.comp hk) hp)

theorem challengeWord_lift (sid : Sid) (i : Fin 2) (R : ReadFields F sid)
    (w : FieldWidths F D T) (v : FieldValidity F D T) (seed : ∀ k, (F k).Seed)
    (hseed : ComputableInPolyTime (fun k => word (F k).seedCode (seed k)) encUnary encBits)
    {α : Type} {input : α ↪ Word} {k : α → ℕ} {d h : α → Word}
    (hk : ComputableInPolyTime k input encUnary)
    (hd : ComputableInPolyTime d input encBits) (hh : ComputableInPolyTime h input encBits) :
    IsOraclePPTOn input encBits (fun a => challengeWord (F (k a)) sid i (seed (k a)) (d a) (h a)) := by
  have hread := packedRead_lift sid i (R.addressWidth.comp hk) (R.answerWidth.comp hk) (w.seed.comp hk)
    (place_lift sid .challenge (R.addressWidth.comp hk) (bitsAppend hd hh))
  exact hread.map_with (f := fun a x => word (F (k a)).seedCode (readWord (F (k a)).seedCode (seed (k a)) x))
    ((CertifiedPartyUniform.normalize_ppt (fun k => (F k).seedCode) seed v.seed hseed).comp
      ((hk.comp (ComputableInPolyTime.fst _ _)).prod (ComputableInPolyTime.snd _ _)))

end QromOT.BatchOT.Global.HonestQPTTags
