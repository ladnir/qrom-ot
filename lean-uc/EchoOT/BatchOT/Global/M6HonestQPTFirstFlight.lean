import EchoOT.BatchOT.Global.M6HonestQPTFirstBatch

/-! Strict implementation of the receiver's complete first flight. -/

noncomputable section
set_option backward.isDefEq.respectTransparency false
namespace EchoOT.BatchOT.Global.M6HonestQPTFirst

open Cslib Cslib.Quantum Cslib.Probability Cslib.Crypto.Protocols.UC Cslib.Crypto.Protocols.UC.Quantum
open EchoOT.BatchOT EchoOT.BatchOTq M6NetworkCodecs M6HonestQPTState M6NetworkPorts SessionRouting
open M6HonestQPTFrame (FieldWidths)
open M6HonestQPTAddrWord M6HonestQPTReadWord M6HonestQPTField
open M6HonestQPTRecord M6HonestQPTSparse M6HonestQPTOrder ReceiverHonestProgram
open Turing.MultiTapeTM ComputableInPolyTime

variable {Sid : Type} [Session Sid] {F : ℕ → Params}
  {D : ∀ k, Fields (F k)} {T : ∀ k, TapeFields (F k)}

section WordPPT

variable {α : Type} {input : α ↪ Word} {k : α → ℕ} {tape : α → Word} {hist : α → List Word}

theorem initial_lift (sid : Sid) (R : ReadFields F sid) (w : FieldWidths F D T) (wa : LocalWidths F)
    (hk : ComputableInPolyTime k input encUnary) (ht : ComputableInPolyTime tape input encBits) :
    ComputableInPolyTime (fun a => initial (T := T) sid (k a) (tape a)) input (encList encBits) := by
  let p := ComputableInPolyTime.fst input encUnary
  let j := ComputableInPolyTime.snd input encUnary
  have hmap := ComputableInPolyTime.range.comp (w.rows.comp hk)
  have h₁ : ComputableInPolyTime (fun a => (List.range (Fintype.card (F (k a)).Row)).map (setupAddr (F (k a))))
      input (encList encBits) :=
    mapWithInput hmap (f := fun a j => setupAddr (F (k a)) j) (setupAddr_lift w wa (hk.comp p) j)
  have h₂ : ComputableInPolyTime (fun a => (List.range (Fintype.card (F (k a)).Row)).map
      (fun j => fAddr (T := T) (k a) j (tape a))) input (encList encBits) :=
    mapWithInput hmap (f := fun a j => fAddr (T := T) (k a) j (tape a))
      (fAddr_lift w wa (hk.comp p) j (ht.comp p))
  exact physicalBatch_lift sid (R.addressWidth.comp hk) ((listAppend encBits).comp (h₁.prod h₂))

theorem next_lift (sid : Sid) (R : ReadFields F sid) (A : Algebra F D) (B : Crypto F D T)
    (w : FieldWidths F D T) (wa : LocalWidths F) (hk : ComputableInPolyTime k input encUnary)
    (ht : ComputableInPolyTime tape input encBits) (hh : ComputableInPolyTime hist input (encList encBits)) :
    ComputableInPolyTime (fun a => next sid R A B (k a) (tape a) (hist a)) input (encList encBits) := by
  let p := ComputableInPolyTime.fst input encUnary
  let j := ComputableInPolyTime.snd input encUnary
  exact physicalBatch_lift sid (R.addressWidth.comp hk)
    (mapWithInput (ComputableInPolyTime.range.comp (w.rows.comp hk))
      (f := fun a j => hAddr sid R A B (k a) j (tape a) (hist a))
      (hAddr_lift sid R A B w wa (hk.comp p) j (ht.comp p) (hh.comp p)))

theorem finish_lift (sid : Sid) (R : ReadFields F sid) (A : Algebra F D) (B : Crypto F D T)
    (w : FieldWidths F D T) (wa : LocalWidths F) (hk : ComputableInPolyTime k input encUnary)
    (ht : ComputableInPolyTime tape input encBits) (hh : ComputableInPolyTime hist input (encList encBits)) :
    ComputableInPolyTime (fun a => finish sid R A B (k a) (tape a) (hist a)) input encBits := by
  let p := ComputableInPolyTime.fst input encUnary
  let j := ComputableInPolyTime.snd input encUnary
  exact bitsFlatten (mapWithInput (ComputableInPolyTime.range.comp (w.rows.comp hk))
    (f := fun a j => outputRow sid R A B (k a) j (tape a) (hist a))
    (outputRow_lift sid R A B w wa (hk.comp p) j (ht.comp p) (hh.comp p)))

end WordPPT

def flight (sid : Sid) (R : ReadFields F sid) (A : Algebra F D) (B : Crypto F D T) (k : ℕ) (tape : Word) :
    FunctionOracleComp (DeviceOperation ⊕ Bool) (Word × Word) := do
  let keys ← staged sid 1 R k (initial (T := T) sid k tape) (next sid R A B k tape) (finish sid R A B k tape)
  (fun d => (keys,d)) <$> packedRead sid 1 (GlobalLayout.addressBits (F k) Sid) (GlobalLayout.answerBits (F k))
    (F k).wb (place sid .first (GlobalLayout.addressBits (F k) Sid) keys)

theorem flight_ppt (sid : Sid) (R : ReadFields F sid) (A : Algebra F D) (B : Crypto F D T)
    (w : FieldWidths F D T) (wa : LocalWidths F)
    {α : Type} {input : α ↪ Word} {k : α → ℕ} {tape : α → Word}
    (hk : ComputableInPolyTime k input encUnary) (ht : ComputableInPolyTime tape input encBits) :
    IsOraclePPTOn input (encProd encBits encBits) (fun a => flight sid R A B (k a) (tape a)) := by
  let p := ComputableInPolyTime.fst input (encList encBits)
  let t := ComputableInPolyTime.snd input (encList encBits)
  have hs := staged_ppt sid 1 R
    (next := fun a h => next sid R A B (k a) (tape a) h)
    (finish := fun a h => finish sid R A B (k a) (tape a) h)
    hk (initial_lift sid R w wa hk ht)
    (next_lift sid R A B w wa (hk.comp p) (ht.comp p) t)
    (finish_lift sid R A B w wa (hk.comp p) (ht.comp p) t)
  let e := encProd input encBits
  have hk' := hk.comp (ComputableInPolyTime.fst input encBits)
  have hz : ComputableInPolyTime (Prod.snd : α × Word → Word) e encBits := ComputableInPolyTime.snd _ _
  have hd := packedRead_lift sid 1 (R.addressWidth.comp hk') (R.answerWidth.comp hk')
    (w.digest.comp hk') (place_lift sid .first (R.addressWidth.comp hk') hz)
  exact hs.bind_with (hd.map_with (f := fun a d => (a.2,d))
    ((hz.comp (ComputableInPolyTime.fst e encBits)).prod (ComputableInPolyTime.snd _ _)))

theorem flight_exact (sid : Sid) (R : ReadFields F sid) (A : Algebra F D) (B : Crypto F D T)
    (k limit : ℕ) (r : RecvCoins (F k)) :
    flight sid R A B k (word (recvCoins (F k) (T k) (D k)) r) =
      (fun (p : (F k).Flight1 × BitVec (F k).wb) => (word (flight1Code (F k)) p.1,VecWord _ p.2)) <$>
        ProbOracleComp.simulate (rawInterpret (F k) sid 1 limit) (OTReal.firstFlight (R.fallback k) r) := by
  unfold flight OTReal.firstFlight
  rw [keys_exact,bind_map_left,ProbOracleComp.simulate_bind,map_bind]
  apply bind_congr
  intro keys
  have he : place sid .first (GlobalLayout.addressBits (F k) Sid) (word (flight1Code (F k)) keys) =
      List.ofFn (GlobalLayout.encode sid .first (code (F k).Flight1 keys)) :=
    place_exact sid .first (code (F k).Flight1 keys)
  rw [he]
  have h := packedRead_exact sid 1 HashPort.first (code (F k).Flight1 keys) limit
  change _ = packedRead sid 1 (GlobalLayout.addressBits (F k) Sid) (GlobalLayout.answerBits (F k))
    (F k).wb (List.ofFn (GlobalLayout.encode sid .first (code (F k).Flight1 keys))) at h
  rw [← h]
  simp only [Functor.map_map,first,ReceiverHonestProgram.get,bind_pure_comp,
    ProbOracleComp.simulate_map,ProbOracleComp.simulate_query]
  congr 1
  funext v
  change (_,List.ofFn v) = (_,List.ofFn (bitVecEquiv (F k).wb ((bitVecEquiv (F k).wb).symm v)))
  rw [Equiv.apply_symm_apply]

end EchoOT.BatchOT.Global.M6HonestQPTFirst
