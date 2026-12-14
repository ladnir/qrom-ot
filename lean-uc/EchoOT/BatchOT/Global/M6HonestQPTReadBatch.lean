import EchoOT.BatchOT.Global.M6HonestQPTMainRead

/-! Execute a complete batch of main reads through the actual sparse fallback. -/

noncomputable section
set_option backward.isDefEq.respectTransparency false
namespace EchoOT.BatchOT.Global.M6HonestQPTReadWord

open Cslib Cslib.Quantum Cslib.Probability Cslib.Crypto.Protocols.UC Cslib.Crypto.Protocols.UC.Quantum
open EchoOT.BatchOTq SessionRouting GlobalLayout BasisGates M6SimLower
open Turing.MultiTapeTM ComputableInPolyTime DepWordInterface
open M6HonestQPTAtomic M6HonestQPTRecord M6HonestQPTSparse

variable {Sid : Type} [Session Sid]

/-- The only two operations that depend on the primitive answer domains:
a total encoded default table and a total validator on address/answer words. -/
structure ReadFields (F : ℕ → Params) (sid : Sid) where
  fallback : ∀ k, (F k).Table
  fallbackWord : ℕ → List Bool → List Bool
  valid : ℕ → List Bool → List Bool → Bool
  fallback_ppt : ComputableInPolyTime (fun p : ℕ × List Bool => fallbackWord p.1 p.2)
    (encProd encUnary encBits) encBits
  valid_ppt : ComputableInPolyTime (fun p : ℕ × List Bool × List Bool => valid p.1 p.2.1 p.2.2)
    (encProd encUnary (encProd encBits encBits)) encBool
  fallback_exact : ∀ k (x : (F k).Addr), fallbackWord k (keyWord sid x) =
    List.ofFn (Compact.mainEnc (F k) x (fallback k x))
  valid_exact : ∀ k (x : (F k).Addr) raw, valid k (keyWord sid x) raw = M6SimQPT.mainValid x raw
  addressWidth : ComputableInPolyTime (fun k => addressBits (F k) Sid) encUnary encUnary
  answerWidth : ComputableInPolyTime (fun k => answerBits (F k)) encUnary encUnary
  nativeWidth : ComputableInPolyTime (fun k => (F k).w) encUnary encUnary

def readStep {F : ℕ → Params} (sid : Sid) (i : Fin 2) (D : ReadFields F sid) (k : ℕ) (key : List Bool)
    (history : List (List Bool)) : FunctionOracleComp (DeviceOperation ⊕ Bool) (List Bool) :=
  mainRead sid i (addressBits (F k) Sid) (answerBits (F k)) (F k).w key (D.fallbackWord k key)
    history (D.valid k key)

theorem readStep_ppt {F : ℕ → Params} (sid : Sid) (i : Fin 2) (D : ReadFields F sid)
    {α : Type} {input : α ↪ List Bool} {k : α → ℕ}
    (hk : ComputableInPolyTime k input encUnary) :
    IsOraclePPTOn (encProd input (encProd encBits (encList encBits))) encBits
      (fun x : α × List Bool × List (List Bool) => readStep sid i D (k x.1) x.2.1 x.2.2) := by
  let E := encProd input (encProd encBits (encList encBits))
  have hpar : ComputableInPolyTime (fun x : α × List Bool × List (List Bool) => k x.1) E encUnary :=
    hk.comp (ComputableInPolyTime.fst _ _)
  have hx : ComputableInPolyTime (fun x : α × List Bool × List (List Bool) => x.2.1) E encBits :=
    (ComputableInPolyTime.fst _ _).comp (ComputableInPolyTime.snd _ _)
  have hh : ComputableInPolyTime (fun x : α × List Bool × List (List Bool) => x.2.2) E (encList encBits) :=
    (ComputableInPolyTime.snd _ _).comp (ComputableInPolyTime.snd _ _)
  let arg := ComputableInPolyTime.fst E encBits
  exact mainRead_lift sid i (D.addressWidth.comp hpar) (D.answerWidth.comp hpar)
    (D.nativeWidth.comp hpar) hx (D.fallback_ppt.comp (hpar.prod hx)) hh
    (D.valid_ppt.comp ((hpar.comp arg).prod ((hx.comp arg).prod (ComputableInPolyTime.snd _ _))))

abbrev rawInterpret (P : Params) (sid : Sid) (i : Fin 2) (limit : ℕ)
    (a : ReceiverPhysicalTrigger.Action P) :
      FunctionOracleComp (DeviceOperation ⊕ Bool) (ReceiverPhysicalTrigger.ActionSpec P a) :=
  let pos : WirePos (ReceiverReal.Reg P Sid ⊕ Empty) := WirePos.frame
    ⟨Fin.val,Fin.val_injective⟩ 0 (Equiv.equivOfIsEmpty Empty (Fin 0))
  qLowerWith ((M6SetupWords.words (fun _ => P) sid).atParam 0) (M6SetupWords.lend (P := P) (Sid := Sid) 0)
    pos limit (ProbOracleComp.simulate (replace load) (M6HonestQPTInstall.installedInterpret sid i a))

theorem readStep_exact {F : ℕ → Params} (sid : Sid) (i : Fin 2) (D : ReadFields F sid)
    (k : ℕ) (x : (F k).Addr) (t : List (Entry (F k))) (limit : ℕ) :
    readStep sid i D k (keyWord sid x) (t.map (entry sid)) =
      (fun raw => entry sid ⟨x,(Function.partialInv (Compact.mainEnc (F k) x) raw).getD
        (table (D.fallback k) t x)⟩) <$>
        rawInterpret (F k) sid i limit (.inl ⟨.main,code (F k).Addr x⟩) := by
  simp only [readStep,D.fallback_exact,funext (D.valid_exact k x)]
  exact mainRead_exact sid i (D.fallback k) x t limit

/-- Native address order and old records are preserved on arbitrary basis
replies, with one validated fixed-width append per requested slot. -/
theorem readBatch_exact {F : ℕ → Params} (sid : Sid) (i : Fin 2) (D : ReadFields F sid)
    (k : ℕ) (xs : List (F k).Addr) (t : List (Entry (F k))) (limit : ℕ) :
    Prod.snd <$> OracleComp.iterate xs.length (wordStep (readStep sid i D) k)
      (xs.map (keyWord sid),t.map (entry sid)) =
      List.map (entry sid) <$> ProbOracleComp.simulate (rawInterpret (F k) sid i limit)
        (cellsSparse (D.fallback k) xs t) :=
  wordLoop_eq (keyWord sid) (entry sid) (D.fallback k) k _ _ (fun x t => readStep_exact sid i D k x t limit) xs t

theorem readBatch_ppt {F : ℕ → Params} (sid : Sid) (i : Fin 2) (D : ReadFields F sid)
    {α : Type} {input : α ↪ List Bool} {k : α → ℕ} {addrs initial : α → List (List Bool)}
    (hk : ComputableInPolyTime k input encUnary)
    (ha : ComputableInPolyTime addrs input (encList encBits))
    (hi : ComputableInPolyTime initial input (encList encBits)) :
    IsOraclePPTOn input (encList encBits) (fun a =>
      Prod.snd <$> OracleComp.iterate (addrs a).length (wordStep (fun x => readStep sid i D (k x)) a)
        (addrs a,initial a)) := by
  have hsize := (unary_add' (D.addressWidth.comp hk) (D.answerWidth.comp hk)).polyBounded
  exact wordLoop_ppt _ ha hi (readStep_ppt sid i D hk) _ hsize
    (fun a key t v hv => mainRead_bound sid i (addressBits (F (k a)) Sid) (answerBits (F (k a)))
      (F (k a)).w key (D.fallbackWord (k a) key) t (D.valid (k a) key) (Nat.le_max_left _ _) v hv)

end EchoOT.BatchOT.Global.M6HonestQPTReadWord
