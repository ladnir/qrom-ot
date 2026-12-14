import EchoOT.BatchOT.Global.M6HonestQPTSenderPacketPPT

/-! Real sender tag phase from seed to packed tags and difference. -/

noncomputable section
set_option backward.isDefEq.respectTransparency false
namespace EchoOT.BatchOT.Global.M6HonestQPTSender

open Cslib Cslib.Quantum Cslib.Probability Cslib.Crypto.Protocols.UC.Quantum
open EchoOT.BatchOT EchoOT.BatchOTq M6NetworkPorts M6NetworkCodecs M6HonestQPTState ReceiverHonestProgram
open M6HonestQPTField M6HonestQPTAddrWord M6HonestQPTReadWord M6HonestQPTOrder M6HonestQPTSparse M6HonestQPTRecord
open M6HonestQPTFirst (readLocal readLocal_exact)
open M6HonestQPTTags (CheckIndex expansion deltaOut deltaOut_exact senderTagAddr senderTagAddr_exact tagVector)
open Turing.MultiTapeTM

variable {F : ℕ → Params} {Sid : Type} [Session Sid]
  {D : ∀ k, Fields (F k)} {T : ∀ k, TapeFields (F k)}

def tagFirst (P : Params) (sid : Sid) (seed : Word) : List Word :=
  physicalBatch sid (GlobalLayout.addressBits P Sid) [expansion P seed,M6HonestQPTTags.tweak P seed]

theorem tagFirst_exact (P : Params) (sid : Sid) (ρ : P.Seed) :
    tagFirst P sid (word P.seedCode ρ) = (readOrder (tagReads ρ)).map (keyWord sid) := by
  unfold tagFirst
  rw [show expansion P (word P.seedCode ρ) = addrWord (⟨.checkExp,ρ⟩ : P.Addr) from addr_exact _ _ _,
    show M6HonestQPTTags.tweak P (word P.seedCode ρ) = addrWord (⟨.tweakExp,ρ⟩ : P.Addr) from addr_exact _ _ _,
    ← M6HonestQPTAddresses.tag_eq]
  exact physicalBatch_exact sid (M6HonestQPTAddresses.tag ρ)

def tagAddr (sid : Sid) (R : ReadFields F sid) (A : Algebra F D) (B : Crypto F D T) (O : OddWord F T)
    (I : CheckIndex F D) (k j : ℕ) (tape seed bit : Word) (hist : List Word) : Word :=
  senderTagAddr A B I k j (tapeSalt (T k) tape) seed (readLocal sid R k hist (expansion (F k) seed))
    (tapeLabels (F k) tape) (deltaOut A B k (O.run (k,tapeOdd (T k) tape))
      (readLocal sid R k hist (M6HonestQPTTags.tweak (F k) seed))) bit

theorem tagAddr_exact (sid : Sid) (R : ReadFields F sid) (A : Algebra F D) (B : Crypto F D T)
    (O : OddWord F T) (I : CheckIndex F D) (k : ℕ) (j : (F k).Check) (c : SendCoins (F k))
    (ρ : (F k).Seed) (v : ZMod 2) (t : List (Entry (F k))) :
    let bank := table (R.fallback k) t
    let x := mix (bank.columns ρ j) c.r
    tagAddr sid R A B O I k ((D k).checks j).val (word (sendCoins (F k) (T k)) c)
      (word (F k).seedCode ρ) (word zmod2Code v) (t.map (entry sid)) =
      addrWord (⟨.bit,(c.η,ρ,j,v,lam (F k).π (Sender.delta bank c ρ) v x)⟩ : (F k).Addr) := by
  have he : expansion (F k) (word (F k).seedCode ρ) = addrWord (⟨.checkExp,ρ⟩ : (F k).Addr) := addr_exact _ _ _
  have ht : M6HonestQPTTags.tweak (F k) (word (F k).seedCode ρ) = addrWord (⟨.tweakExp,ρ⟩ : (F k).Addr) := addr_exact _ _ _
  simp only [tagAddr,he,ht,tapeSalt_exact,tapeLabels_exact,tapeOdd_exact,O.exact,readLocal_exact]
  erw [deltaOut_exact]
  exact senderTagAddr_exact A B I k j c ρ (table (R.fallback k) t) v

def tagNext (sid : Sid) (R : ReadFields F sid) (A : Algebra F D) (B : Crypto F D T)
    (O : OddWord F T) (I : CheckIndex F D) (k : ℕ) (tape seed : Word) (hist : List Word) : List Word :=
  let js := List.range (Fintype.card (F k).Check)
  physicalBatch sid (GlobalLayout.addressBits (F k) Sid)
    ((js.map fun j => tagAddr sid R A B O I k j tape seed [false] hist) ++
      (js.map fun j => tagAddr sid R A B O I k j tape seed [true] hist))

private theorem bit0 : word zmod2Code 0 = [false] := by decide
private theorem bit1 : word zmod2Code 1 = [true] := by decide

theorem tagNext_exact (sid : Sid) (R : ReadFields F sid) (A : Algebra F D) (B : Crypto F D T)
    (O : OddWord F T) (I : CheckIndex F D) (k : ℕ) (c : SendCoins (F k)) (ρ : (F k).Seed)
    (t : List (Entry (F k))) :
    tagNext sid R A B O I k (word (sendCoins (F k) (T k)) c) (word (F k).seedCode ρ) (t.map (entry sid)) =
      (readOrder (tagReads₂ c ρ (table (R.fallback k) t))).map (keyWord sid) := by
  let bank := table (R.fallback k) t
  let js := List.finRange (Fintype.card (F k).Check)
  let f (x : (F k).Check × ZMod 2) : (F k).Addr :=
    ⟨.bit,(c.η,ρ,x.1,x.2,lam (F k).π (Sender.delta bank c ρ) x.2 (mix (bank.columns ρ x.1) c.r))⟩
  let xs := (js.map fun i => f ((D k).checks.symm i,0)) ++ (js.map fun i => f ((D k).checks.symm i,1))
  have hx : xs.toFinset = tagReads₂ c ρ bank := dualSet (D k).checks f
  unfold tagNext
  dsimp only
  rw [range_map,range_map,show tagReads₂ c ρ (table (R.fallback k) t) = xs.toFinset from hx.symm,← physicalBatch_exact]
  congr 1
  simp only [xs,js,List.map_append,List.map_map,Function.comp_def]
  congr 1
  · apply List.map_congr_left
    intro j _
    simpa only [Equiv.apply_symm_apply,bit0,f,bank] using tagAddr_exact sid R A B O I k ((D k).checks.symm j) c ρ 0 t
  · apply List.map_congr_left
    intro j _
    simpa only [Equiv.apply_symm_apply,bit1,f,bank] using tagAddr_exact sid R A B O I k ((D k).checks.symm j) c ρ 1 t

def tagItem (sid : Sid) (R : ReadFields F sid) (A : Algebra F D) (B : Crypto F D T) (O : OddWord F T)
    (I : CheckIndex F D) (k j : ℕ) (tape seed bit : Word) (hist : List Word) : Word :=
  B.bitOut.run (k,readLocal sid R k hist (tagAddr sid R A B O I k j tape seed bit hist))

theorem tagItem_exact (sid : Sid) (R : ReadFields F sid) (A : Algebra F D) (B : Crypto F D T)
    (O : OddWord F T) (I : CheckIndex F D) (k : ℕ) (j : (F k).Check)
    (c : SendCoins (F k)) (ρ : (F k).Seed) (v : ZMod 2) (t : List (Entry (F k))) :
    tagItem sid R A B O I k ((D k).checks j).val (word (sendCoins (F k) (T k)) c)
      (word (F k).seedCode ρ) (word zmod2Code v) (t.map (entry sid)) =
      word zmod2Code (Sender.tags (table (R.fallback k) t) c ρ j v) := by
  simp only [tagItem,tagAddr_exact,readLocal_exact]
  exact tagBit_exact B k (table (R.fallback k) t) c ρ j v

def tagFinish (sid : Sid) (R : ReadFields F sid) (A : Algebra F D) (B : Crypto F D T)
    (O : OddWord F T) (I : CheckIndex F D) (k : ℕ) (tape seed : Word) (hist : List Word) : Word :=
  let build j b := tagItem sid R A B O I k j tape seed [b] hist
  ((List.range (Fintype.card (F k).Check)).map (fun j => build j false ++ build j true)).flatten ++
    deltaOut A B k (O.run (k,tapeOdd (T k) tape)) (readLocal sid R k hist (M6HonestQPTTags.tweak (F k) seed))

theorem tagFinish_exact (sid : Sid) (R : ReadFields F sid) (A : Algebra F D) (B : Crypto F D T)
    (O : OddWord F T) (I : CheckIndex F D) (k : ℕ) (c : SendCoins (F k)) (ρ : (F k).Seed)
    (t : List (Entry (F k))) :
    let bank := table (R.fallback k) t
    tagFinish sid R A B O I k (word (sendCoins (F k) (T k)) c) (word (F k).seedCode ρ) (t.map (entry sid)) =
      word (tagVector (F k) (D k)) (Sender.tags bank c ρ) ++ word (F k).labCode (Sender.delta bank c ρ) := by
  have ht : M6HonestQPTTags.tweak (F k) (word (F k).seedCode ρ) = addrWord (⟨.tweakExp,ρ⟩ : (F k).Addr) := addr_exact _ _ _
  dsimp only [tagFinish]
  rw [range_map,ht,tapeOdd_exact,O.exact,readLocal_exact]
  erw [deltaOut_exact]
  change _ = word ((zmod2Code.pi 2).pi (Fintype.card (F k).Check))
    (fun j => Sender.tags (table (R.fallback k) t) c ρ ((D k).checks.symm j)) ++ _
  rw [M6SimQPT.packed_vector]
  congr 2
  apply List.map_congr_left
  intro j _
  rw [M6SimQPT.packed_vector]
  have he : List.finRange 2 = [0,1] := by decide
  rw [he]
  simp only [List.map_cons,List.map_nil,List.flatten_cons,List.flatten_nil,List.append_nil]
  exact congrArg₂ List.append
    (by simpa only [bit0,Equiv.apply_symm_apply] using tagItem_exact sid R A B O I k ((D k).checks.symm j) c ρ 0 t)
    (by simpa only [bit1,Equiv.apply_symm_apply] using tagItem_exact sid R A B O I k ((D k).checks.symm j) c ρ 1 t)

def tagPhase (sid : Sid) (R : ReadFields F sid) (A : Algebra F D) (B : Crypto F D T)
    (O : OddWord F T) (I : CheckIndex F D) (k : ℕ) (tape seed : Word) :
    FunctionOracleComp (DeviceOperation ⊕ Bool) Word :=
  staged sid 0 R k (tagFirst (F k) sid seed) (tagNext sid R A B O I k tape seed)
    (tagFinish sid R A B O I k tape seed)

theorem tagPhase_exact (sid : Sid) (R : ReadFields F sid) (A : Algebra F D) (B : Crypto F D T)
    (O : OddWord F T) (I : CheckIndex F D) (k limit : ℕ) (c : SendCoins (F k)) (ρ : (F k).Seed) :
    tagPhase sid R A B O I k (word (sendCoins (F k) (T k)) c) (word (F k).seedCode ρ) =
      (fun x => word (tagVector (F k) (D k)) x.1 ++ word (F k).labCode x.2) <$>
        ProbOracleComp.simulate (rawInterpret (F k) sid 0 limit)
          (readValue (R.fallback k) (tagReads ρ) (tagReads₂ c ρ) (fun t => (Sender.tags t c ρ,Sender.delta t c ρ))) := by
  rw [tagPhase,tagFirst_exact]
  exact staged_exact sid 0 R k limit _ _ _ _ _ _
    (tagNext_exact sid R A B O I k c ρ) (tagFinish_exact sid R A B O I k c ρ)

end EchoOT.BatchOT.Global.M6HonestQPTSender
