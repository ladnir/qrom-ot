import EchoOT.BatchOT.Global.M6HonestQPTTagPacket

/-! The finite check and label computation at the receiver's confirmation. -/

noncomputable section
set_option backward.isDefEq.respectTransparency false
namespace EchoOT.BatchOT.Global.M6HonestQPTTags

open Cslib Cslib.Quantum Cslib.Probability Cslib.Crypto.Protocols.UC.Quantum
open EchoOT.BatchOT EchoOT.BatchOTq M6NetworkPorts M6NetworkCodecs M6HonestQPTState ReceiverHonestProgram
open M6HonestQPTField M6HonestQPTReadWord M6HonestQPTAddrWord M6HonestQPTRecord M6HonestQPTSparse M6HonestQPTOrder
open M6HonestQPTFirst (LocalWidths readLocal readLocal_exact)
open M6HonestQPTFrame (FieldWidths tapeRow slice)
open Turing.MultiTapeTM

variable {F : ℕ → Params} {Sid : Type} [Session Sid]
  {D : ∀ k, Fields (F k)} {T : ∀ k, TapeFields (F k)}

private theorem range_map {X : Type} (n : ℕ) (f : ℕ → X) :
    (List.range n).map f = (List.finRange n).map (fun j => f j.val) := by
  change _ = (List.ofFn id).map (fun j : Fin n => f j.val)
  rw [List.map_range_eq_ofFn,List.map_ofFn]
  rfl

def labelsPacked (sid : Sid) (R : ReadFields F sid) (A : Algebra F D) (B : Crypto F D T)
    (k : ℕ) (tape seed packet : Word) (hist : List Word) : Word :=
  ((List.range (Fintype.card (F k).Row)).map (fun i => labelRow sid R A B k i tape seed packet hist)).flatten

theorem labelsPacked_exact (sid : Sid) (R : ReadFields F sid) (A : Algebra F D) (B : Crypto F D T)
    (k : ℕ) (r : RecvCoins (F k)) (ρ : (F k).Seed) (p : (F k).Packet) (t : List (Entry (F k))) :
    labelsPacked sid R A B k (word (recvCoins (F k) (T k) (D k)) r) (word (F k).seedCode ρ)
      (word (packetCode (F k)) p) (t.map (entry sid)) =
      word (rows (F k) (F k).labCode) (Receiver.labels (table (R.fallback k) t) r ρ p) := by
  unfold labelsPacked
  rw [range_map]
  change _ = word ((F k).labCode.pi (Fintype.card (F k).Row))
    (fun i => Receiver.labels (table (R.fallback k) t) r ρ p ((F k).rowEnum.symm i))
  rw [M6SimQPT.packed_vector]
  congr 1
  apply List.map_congr_left
  intro i _
  simpa only [Equiv.apply_symm_apply] using labelRow_exact sid R A B k ((F k).rowEnum.symm i) r ρ p t

def initialCheck (sid : Sid) (k : ℕ) (seed : Word) : List Word :=
  physicalBatch sid (GlobalLayout.addressBits (F k) Sid) [shared (F k),tweak (F k) seed,expansion (F k) seed]

theorem initialCheck_exact (sid : Sid) (k : ℕ) (r : RecvCoins (F k)) :
    initialCheck (F := F) sid k (word (F k).seedCode r.ρ) =
      (readOrder (flight4Reads r)).map (keyWord sid) := by
  unfold initialCheck
  rw [show shared (F k) = addrWord (⟨.setupShared,()⟩ : (F k).Addr) from addr_exact (F k) .setupShared (),
      show tweak (F k) (word (F k).seedCode r.ρ) = addrWord (⟨.tweakExp,r.ρ⟩ : (F k).Addr) from addr_exact _ _ _,
      show expansion (F k) (word (F k).seedCode r.ρ) = addrWord (⟨.checkExp,r.ρ⟩ : (F k).Addr) from addr_exact _ _ _,
      ← M6HonestQPTAddresses.check_eq]
  exact physicalBatch_exact sid (M6HonestQPTAddresses.check r)

def nextCheck (sid : Sid) (R : ReadFields F sid) (A : Algebra F D) (B : Crypto F D T)
    (I : CheckIndex F D) (k : ℕ) (tape seed packet : Word) (hist : List Word) : List Word :=
  let labels := labelsPacked sid R A B k tape seed packet hist
  let exp := readLocal sid R k hist (expansion (F k) seed)
  physicalBatch sid (GlobalLayout.addressBits (F k) Sid) ((List.range (Fintype.card (F k).Check)).map
    (fun j => receiverTagAddr A B I k j (packetSalt (F k) packet) seed exp labels))

theorem nextCheck_exact (sid : Sid) (R : ReadFields F sid) (A : Algebra F D) (B : Crypto F D T)
    (I : CheckIndex F D) (k : ℕ) (r : RecvCoins (F k)) (f4 : (F k).Flight4) (t : List (Entry (F k))) :
    nextCheck sid R A B I k (word (recvCoins (F k) (T k) (D k)) r) (word (F k).seedCode r.ρ)
      (word (packetCode (F k)) f4.1) (t.map (entry sid)) =
      (readOrder (flight4Reads₂ r f4 (table (R.fallback k) t))).map (keyWord sid) := by
  unfold nextCheck
  dsimp only
  rw [range_map,← M6HonestQPTAddresses.check₂_eq ((D k).checks),← physicalBatch_exact]
  congr 1
  let bank := table (R.fallback k) t
  let xs := (List.finRange (Fintype.card (F k).Check)).map (D k).checks.symm
  have he : M6HonestQPTAddresses.check₂ (D k).checks r f4 bank = xs.map (fun j =>
      let labels := Receiver.labels bank r r.ρ f4.1
      let x := mix (bank.columns r.ρ j) labels
      (⟨.bit,(f4.1.1,r.ρ,j,(F k).π x,x)⟩ : (F k).Addr)) := rfl
  rw [show M6HonestQPTAddresses.check₂ (D k).checks r f4 (table (R.fallback k) t) = _ from he]
  simp only [xs,List.map_map,Function.comp_def,labelsPacked_exact,packetSalt_exact]
  have hex : expansion (F k) (word (F k).seedCode r.ρ) = addrWord (⟨.checkExp,r.ρ⟩ : (F k).Addr) := addr_exact _ _ _
  rw [hex]
  simp only [readLocal_exact]
  apply List.map_congr_left
  intro j _
  simpa only [Equiv.apply_symm_apply] using receiverTagAddr_exact A B I k ((D k).checks.symm j)
    f4.1.1 r.ρ bank (Receiver.labels bank r r.ρ f4.1)

end EchoOT.BatchOT.Global.M6HonestQPTTags
