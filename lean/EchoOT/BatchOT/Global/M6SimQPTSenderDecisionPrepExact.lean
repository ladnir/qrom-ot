import EchoOT.BatchOT.Global.M6SimQPTSenderDecisionPrep

namespace EchoOT.BatchOT.Global.M6SimQPTExplicit
open Cslib Cslib.Crypto.Protocols.UC.Quantum
open EchoOT.BatchOT EchoOT.BatchOTq Compact CorruptSender
open M6NetworkCodecs M6NetworkPorts M6HonestQPTState M6HonestQPTField M6HonestQPTTags
open M6HonestQPTAddrWord M6HonestQPTOrder M6HonestQPTReadWord M6HonestQPTRecord M6HonestQPTSparse
open M6HonestQPTFirst (readLocal_exact)

variable {F : ℕ → Params} {D : ∀ k, Fields (F k)} {T : ∀ k, TapeFields (F k)}
  {Sid : Type} [Session Sid]

theorem decisionPrep_exact (sid : Sid) (R : ReadFields F sid) (A : Algebra F D) (B : Crypto F D T)
    (I : CheckIndex F D) (k : ℕ) (seed : (F k).Seed) (keys : (F k).Row × ZMod 2 → (F k).KeyCoins)
    (p : (F k).Packet) (b : (F k).Row → ZMod 2) (t : List (Entry (F k))) :
    let V := (table (R.fallback k) t).viewAt p.1 seed
    let labs := labelsAt V (Function.curry keys) p b
    let l := word (rows (F k) (F k).labCode) labs
    decisionPrep sid R A B I k (word (M6SimQPT.keyTape (F k) (T k)) keys) (word (rows (F k) zmod2Code) b)
      (word (F k).seedCode seed) (word (packetCode (F k)) p) (t.map (entry sid)) =
    (l,List.ofFn (fun i => word (F k).labCode (diff V (Function.curry keys) p ((F k).rowEnum.symm i))),
      checkColumns A B I k (mainWord (F k) .checkExp V.checkVal) l) := by
  dsimp only [decisionPrep]
  rw [show shared (F k) = addrWord (⟨.setupShared,()⟩ : (F k).Addr) from addr_exact (F k) .setupShared (),
    show expansion (F k) (word (F k).seedCode seed) = addrWord (⟨.checkExp,seed⟩ : (F k).Addr) from addr_exact (F k) .checkExp seed,
    show M6HonestQPTTags.tweak (F k) (word (F k).seedCode seed) = addrWord (⟨.tweakExp,seed⟩ : (F k).Addr) from addr_exact (F k) .tweakExp seed,
    readLocal_exact,readLocal_exact,readLocal_exact]
  let V := (table (R.fallback k) t).viewAt p.1 seed
  erw [decisionRowVector_exact A B k keys b p V]
  simp only [List.finRange,List.map_ofFn]
  have hv : word (rows (F k) (F k).labCode) (labelsAt V (Function.curry keys) p b) =
      (List.ofFn fun i => word (F k).labCode (labelsAt V (Function.curry keys) p b ((F k).rowEnum.symm i))).flatten := by
    rw [rows,M6FixedCodec.word_transfer,M6SimQPT.packed_vector,List.finRange,List.map_ofFn]
    rfl
  rw [hv]
  rfl

end EchoOT.BatchOT.Global.M6SimQPTExplicit
