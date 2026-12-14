import EchoOT.BatchOT.Global.M6HonestQPTSenderPacketRows

/-! Real sender packet generation performs the actual two adaptive read batches. -/

noncomputable section
set_option backward.isDefEq.respectTransparency false
namespace EchoOT.BatchOT.Global.M6HonestQPTSender

open Cslib Cslib.Quantum Cslib.Probability Cslib.Crypto.Protocols.UC.Quantum
open EchoOT.BatchOT EchoOT.BatchOTq M6NetworkPorts M6NetworkCodecs M6HonestQPTState ReceiverHonestProgram
open M6HonestQPTField M6HonestQPTAddrWord M6HonestQPTReadWord M6HonestQPTOrder M6HonestQPTSparse M6HonestQPTRecord
open M6HonestQPTFirst (setupAddr setupAddr_exact)
open M6HonestQPTTags (shared)
open Turing.MultiTapeTM

variable {F : ℕ → Params} {Sid : Type} [Session Sid]
  {D : ∀ k, Fields (F k)} {T : ∀ k, TapeFields (F k)}

theorem range_map {X : Type} (n : ℕ) (f : ℕ → X) :
    (List.range n).map f = (List.finRange n).map (fun j => f j.val) := by
  change _ = (List.ofFn id).map (fun j : Fin n => f j.val)
  rw [List.map_range_eq_ofFn,List.map_ofFn]
  rfl

theorem dualSet {X Y : Type} [Fintype X] [DecidableEq Y] (e : X ≃ Fin (Fintype.card X))
    (f : X × ZMod 2 → Y) :
    (((List.finRange (Fintype.card X)).map (fun i => f (e.symm i,0))) ++
      ((List.finRange (Fintype.card X)).map (fun i => f (e.symm i,1)))).toFinset =
      Finset.univ.image f := by
  ext y
  simp only [List.toFinset_append,Finset.mem_union,Finset.mem_image,List.mem_toFinset,List.mem_map,
    List.mem_finRange,Finset.mem_univ,true_and]
  constructor
  · rintro (⟨i,hi⟩|⟨i,hi⟩)
    · exact ⟨(e.symm i,0),hi⟩
    · exact ⟨(e.symm i,1),hi⟩
  · rintro ⟨⟨i,b⟩,hi⟩
    rcases (show ∀ b : ZMod 2, b = 0 ∨ b = 1 by decide) b with rfl | rfl
    · exact Or.inl ⟨e i,by simpa only [Equiv.symm_apply_apply] using hi⟩
    · exact Or.inr ⟨e i,by simpa only [Equiv.symm_apply_apply] using hi⟩

private theorem bit0 : word zmod2Code 0 = [false] := by decide
private theorem bit1 : word zmod2Code 1 = [true] := by decide

def packetFirst (P : Params) (sid : Sid) (keys : Word) : List Word :=
  let rows := List.range (Fintype.card P.Row)
  physicalBatch sid (GlobalLayout.addressBits P Sid)
    (rows.map (setupAddr P) ++ [shared P] ++ (rows.map fun i => hAddr P keys [false] i) ++
      (rows.map fun i => hAddr P keys [true] i))

theorem packetFirst_exact (P : Params) (sid : Sid) (K : P.Flight1) :
    packetFirst P sid (word (flight1Code P) K) = (readOrder (packetReads K)).map (keyWord sid) := by
  let rows := List.finRange (Fintype.card P.Row)
  let f (x : P.Row × ZMod 2) : P.Addr := ⟨.addrH,(x.1,x.2,(K x.1).1,(K x.1).2 x.2)⟩
  let g (i : P.Row) : P.Addr := ⟨.setupRow,i⟩
  let xs := rows.map (fun i => g (P.rowEnum.symm i)) ++ [⟨.setupShared,()⟩] ++
    ((rows.map fun i => f (P.rowEnum.symm i,0)) ++ (rows.map fun i => f (P.rowEnum.symm i,1)))
  have hrows : (rows.map (fun i => g (P.rowEnum.symm i))).toFinset = Finset.univ.image g := by
    ext x
    simp only [List.mem_toFinset,List.mem_map,rows,List.mem_finRange,true_and,Finset.mem_image,Finset.mem_univ]
    exact ⟨fun ⟨i,h⟩ => ⟨P.rowEnum.symm i,h⟩,fun ⟨i,h⟩ => ⟨P.rowEnum i,by simpa only [Equiv.symm_apply_apply] using h⟩⟩
  have hx : xs.toFinset = packetReads K := by
    simp only [xs,List.toFinset_append,hrows,rows,dualSet P.rowEnum f,packetReads,List.toFinset_cons,List.toFinset_nil]
    rfl
  unfold packetFirst
  dsimp only
  rw [range_map,range_map,range_map,← hx,← physicalBatch_exact]
  congr 1
  simp only [xs,rows,List.map_append,List.map_map,Function.comp_def,List.map_cons,List.map_nil,List.append_assoc]
  have hs : shared P = addrWord (⟨.setupShared,()⟩ : P.Addr) := addr_exact P .setupShared ()
  rw [hs]
  congr 1
  · apply List.map_congr_left
    intro i _
    simpa only [Equiv.apply_symm_apply,g] using setupAddr_exact P (P.rowEnum.symm i)
  · apply congrArg (fun w => addrWord (⟨.setupShared,()⟩ : P.Addr) :: w)
    change
      ((List.finRange (Fintype.card P.Row)).map (fun j => hAddr P (word (flight1Code P) K) [false] j.val)) ++
        ((List.finRange (Fintype.card P.Row)).map (fun j => hAddr P (word (flight1Code P) K) [true] j.val)) =
      ((List.finRange (Fintype.card P.Row)).map (fun j => addrWord (f (P.rowEnum.symm j,0)))) ++
        ((List.finRange (Fintype.card P.Row)).map (fun j => addrWord (f (P.rowEnum.symm j,1))))
    apply congrArg₂ List.append
    · apply List.map_congr_left
      intro i _
      simpa only [Equiv.apply_symm_apply,bit0,f] using hAddr_exact P K (P.rowEnum.symm i) 0
    · apply List.map_congr_left
      intro i _
      simpa only [Equiv.apply_symm_apply,bit1,f] using hAddr_exact P K (P.rowEnum.symm i) 1

def packetNext (sid : Sid) (R : ReadFields F sid) (A : Algebra F D) (B : Crypto F D T)
    (k : ℕ) (keys : Word) (hist : List Word) : List Word :=
  let rows := List.range (Fintype.card (F k).Row)
  physicalBatch sid (GlobalLayout.addressBits (F k) Sid)
    ((rows.map fun i => fAddr sid R A B k i keys [false] hist) ++ (rows.map fun i => fAddr sid R A B k i keys [true] hist))

theorem packetNext_exact (sid : Sid) (R : ReadFields F sid) (A : Algebra F D) (B : Crypto F D T)
    (k : ℕ) (K : (F k).Flight1) (t : List (Entry (F k))) :
    packetNext sid R A B k (word (flight1Code (F k)) K) (t.map (entry sid)) =
      (readOrder (packetReads₂ K (table (R.fallback k) t))).map (keyWord sid) := by
  let rows := List.finRange (Fintype.card (F k).Row)
  let f (x : (F k).Row × ZMod 2) : (F k).Addr :=
    ⟨.addrF,(x.1,x.2,openedPoint (F k) K (table (R.fallback k) t) x.1 x.2)⟩
  let xs := (rows.map fun i => f ((F k).rowEnum.symm i,0)) ++ (rows.map fun i => f ((F k).rowEnum.symm i,1))
  have hx : xs.toFinset = packetReads₂ K (table (R.fallback k) t) :=
    dualSet (F k).rowEnum f
  unfold packetNext
  dsimp only
  rw [range_map,range_map,← hx,← physicalBatch_exact]
  congr 1
  simp only [xs,rows,List.map_append,List.map_map,Function.comp_def]
  congr 1
  · apply List.map_congr_left
    intro i _
    simpa only [Equiv.apply_symm_apply,bit0,f] using
      fAddr_exact sid R A B k K ((F k).rowEnum.symm i) 0 t
  · apply List.map_congr_left
    intro i _
    simpa only [Equiv.apply_symm_apply,bit1,f] using
      fAddr_exact sid R A B k K ((F k).rowEnum.symm i) 1 t

def packetFinish (sid : Sid) (R : ReadFields F sid) (A : Algebra F D) (B : Crypto F D T) (O : OddWord F T)
    (k : ℕ) (tape keys : Word) (hist : List Word) : Word :=
  tapeSalt (T k) tape ++ tapeOffset (T k) tape false ++ tapeOffset (T k) tape true ++
    ((List.range (Fintype.card (F k).Row)).map (fun i => cipherRow sid R A B O k i tape keys hist)).flatten

theorem packetFinish_exact (sid : Sid) (R : ReadFields F sid) (A : Algebra F D) (B : Crypto F D T) (O : OddWord F T)
    (k : ℕ) (c : SendCoins (F k)) (K : (F k).Flight1) (t : List (Entry (F k))) :
    packetFinish sid R A B O k (word (sendCoins (F k) (T k)) c)
      (word (flight1Code (F k)) K) (t.map (entry sid)) =
      word (packetCode (F k)) (Sender.packet (table (R.fallback k) t) c K) := by
  simp only [packetFinish,tapeSalt_exact,tapeOffset_exact,ite_true,Bool.false_eq_true,ite_false]
  rw [range_map]
  simp only [packetCode,M6PartyUniform.word_prod,Sender.packet,List.append_assoc]
  congr 3
  erw [M6SimQPT.packed_vector (F k).rowCtCode]
  congr 1
  apply List.map_congr_left
  intro i _
  change _ = word (F k).rowCtCode ((Sender.packet (table (R.fallback k) t) c K).2.2.2 ((F k).rowEnum.symm i))
  simpa only [Equiv.apply_symm_apply] using cipherRow_exact sid R A B O k c K ((F k).rowEnum.symm i) t

def packetPhase (sid : Sid) (R : ReadFields F sid) (A : Algebra F D) (B : Crypto F D T) (O : OddWord F T)
    (k : ℕ) (tape keys : Word) : FunctionOracleComp (DeviceOperation ⊕ Bool) Word :=
  staged sid 0 R k (packetFirst (F k) sid keys) (packetNext sid R A B k keys) (packetFinish sid R A B O k tape keys)

theorem packetPhase_exact (sid : Sid) (R : ReadFields F sid) (A : Algebra F D) (B : Crypto F D T) (O : OddWord F T)
    (k limit : ℕ) (c : SendCoins (F k)) (K : (F k).Flight1) :
    packetPhase sid R A B O k (word (sendCoins (F k) (T k)) c) (word (flight1Code (F k)) K) =
      word (packetCode (F k)) <$> ProbOracleComp.simulate (rawInterpret (F k) sid 0 limit)
        (readValue (R.fallback k) (packetReads K) (packetReads₂ K) (fun t => Sender.packet t c K)) := by
  rw [packetPhase,packetFirst_exact]
  exact staged_exact sid 0 R k limit _ _ _ _ _ _
    (packetNext_exact sid R A B k K) (packetFinish_exact sid R A B O k c K)

end EchoOT.BatchOT.Global.M6HonestQPTSender
