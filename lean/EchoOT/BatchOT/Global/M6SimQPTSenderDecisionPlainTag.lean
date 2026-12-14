import EchoOT.BatchOT.Global.M6SimQPTSenderDecisionTags

namespace EchoOT.BatchOT.Global.M6SimQPTExplicit
open Cslib Cslib.Crypto.Protocols.UC.Quantum
open EchoOT.BatchOT EchoOT.BatchOTq
open M6NetworkCodecs M6NetworkPorts M6HonestQPTField M6HonestQPTTags
open M6HonestQPTAddrWord M6HonestQPTOrder M6HonestQPTReadWord M6HonestQPTRecord M6HonestQPTSparse
open M6HonestQPTFirst (LocalWidths readLocal readLocal_exact readLocal_lift)
open Turing.MultiTapeTM ComputableInPolyTime

variable {F : ℕ → Params} {D : ∀ k, Fields (F k)} {T : ∀ k, M6HonestQPTState.TapeFields (F k)}
  {Sid : Type} [Session Sid]

def plainTagAddr (A : Algebra F D) (I : CheckIndex F D) (k j : ℕ) (salt seed label : Word) : Word :=
  addr (F k) .bit (salt ++ seed ++ I.run k j ++ A.parity.run (k,label) ++ label)

theorem plainTagAddr_exact (A : Algebra F D) (I : CheckIndex F D) (k : ℕ) (j : (F k).Check)
    (salt : (F k).Salt) (seed : (F k).Seed) (label : (F k).L) :
    plainTagAddr A I k ((D k).checks j).val (word (F k).saltCode salt) (word (F k).seedCode seed)
      (word (F k).labCode label) = addrWord (⟨.bit,(salt,seed,j,(F k).π label,label)⟩ : (F k).Addr) := by
  simp only [plainTagAddr,I.exact,A.parity.exact]
  exact tag_exact salt seed j _ _

theorem plainTagAddr_lift (A : Algebra F D) (I : CheckIndex F D) (wa : LocalWidths F)
    {X : Type} {input : X ↪ Word} {k j : X → ℕ} {salt seed label : X → Word}
    (hk : ComputableInPolyTime k input encUnary) (hj : ComputableInPolyTime j input encUnary)
    (hs : ComputableInPolyTime salt input encBits) (hr : ComputableInPolyTime seed input encBits)
    (hl : ComputableInPolyTime label input encBits) :
    ComputableInPolyTime (fun x => plainTagAddr A I (k x) (j x) (salt x) (seed x) (label x)) input encBits :=
  addr_lift .bit wa hk (bitsAppend (bitsAppend (bitsAppend (bitsAppend hs hr)
    (I.ppt.comp (hk.prod hj))) (A.parity.lift hk hl)) hl)

def plainTagCheck (sid : Sid) (R : ReadFields F sid) (A : Algebra F D) (B : Crypto F D T)
    (I : CheckIndex F D) (k j : ℕ) (salt seed label tags : Word) (hist : List Word) : Bool :=
  checkBit B k (tagAt tags (A.parity.run (k,label)) j)
    (readLocal sid R k hist (plainTagAddr A I k j salt seed label))

theorem plainTagCheck_lift (sid : Sid) (R : ReadFields F sid) (A : Algebra F D) (B : Crypto F D T)
    (I : CheckIndex F D) (wa : LocalWidths F)
    {X : Type} {input : X ↪ Word} {k j : X → ℕ} {salt seed label tags : X → Word} {hist : X → List Word}
    (hk : ComputableInPolyTime k input encUnary) (hj : ComputableInPolyTime j input encUnary)
    (hs : ComputableInPolyTime salt input encBits) (hr : ComputableInPolyTime seed input encBits)
    (hl : ComputableInPolyTime label input encBits)
    (ht : ComputableInPolyTime tags input encBits) (hh : ComputableInPolyTime hist input (encList encBits)) :
    ComputableInPolyTime (fun x => plainTagCheck sid R A B I (k x) (j x) (salt x) (seed x) (label x) (tags x) (hist x))
      input encBool :=
  checkBit_lift B hk (tagAt_lift hj ht (A.parity.lift hk hl))
    (readLocal_lift sid R hk hh (plainTagAddr_lift A I wa hk hj hs hr hl))

theorem plainTagCheck_exact (sid : Sid) (R : ReadFields F sid) (A : Algebra F D) (B : Crypto F D T)
    (I : CheckIndex F D) (k : ℕ) (j : (F k).Check) (salt : (F k).Salt) (seed : (F k).Seed)
    (label : (F k).L) (tags : (F k).Check → ZMod 2 → ZMod 2) (t : List (Entry (F k))) :
    plainTagCheck sid R A B I k ((D k).checks j).val (word (F k).saltCode salt) (word (F k).seedCode seed)
      (word (F k).labCode label) (word (tagVector (F k) (D k)) tags) (t.map (entry sid)) =
    decide (tags j ((F k).π label) = (table (R.fallback k) t).bit salt seed j ((F k).π label) label) := by
  simp only [plainTagCheck,A.parity.exact,tagAt_exact,plainTagAddr_exact,readLocal_exact]
  exact checkBit_exact B k (tags j ((F k).π label))
    ((table (R.fallback k) t).bit salt seed j ((F k).π label) label)

end EchoOT.BatchOT.Global.M6SimQPTExplicit
