import EchoOT.BatchOT.Global.M6SimQPTSenderDecisionPayload
import EchoOT.BatchOT.Global.M6HonestQPTTagCheckFinish
import EchoOT.BatchOT.Global.M6HonestQPTTagCheckRowsPPT

namespace EchoOT.BatchOT.Global.M6SimQPTExplicit
open Cslib Cslib.Crypto.Protocols.UC.Quantum
open EchoOT.BatchOT EchoOT.BatchOTq Compact CorruptSender
open M6NetworkCodecs M6NetworkPorts M6HonestQPTState M6HonestQPTField M6HonestQPTTags
open M6HonestQPTAddrWord M6HonestQPTOrder M6HonestQPTReadWord M6HonestQPTRecord M6HonestQPTSparse
open M6HonestQPTFirst (LocalWidths readLocal readLocal_exact readLocal_lift)
open M6HonestQPTFrame (FieldWidths)
open Turing.MultiTapeTM ComputableInPolyTime

variable {F : ℕ → Params} {D : ∀ k, Fields (F k)} {T : ∀ k, TapeFields (F k)}
  {Sid : Type} [Session Sid]

def shiftedTagAddr (A : Algebra F D) (I : CheckIndex F D) (k j : ℕ)
    (salt seed label delta : Word) : Word :=
  let v := xor (A.parity.run (k,label)) [true]
  let x := A.labAdd.run (k,label,delta)
  addr (F k) .bit (salt ++ seed ++ I.run k j ++ v ++ x)

theorem shiftedTagAddr_exact (A : Algebra F D) (I : CheckIndex F D) (k : ℕ)
    (j : (F k).Check) (salt : (F k).Salt) (seed : (F k).Seed) (label delta : (F k).L) :
    shiftedTagAddr A I k ((D k).checks j).val (word (F k).saltCode salt) (word (F k).seedCode seed)
      (word (F k).labCode label) (word (F k).labCode delta) =
    addrWord (⟨.bit,(salt,seed,j,(F k).π label + 1,label + delta)⟩ : (F k).Addr) := by
  have h1 : [true] = word zmod2Code 1 := rfl
  simp only [shiftedTagAddr,h1,A.parity.exact,xor_word,A.labAdd.exact,I.exact]
  exact tag_exact salt seed j _ _

theorem shiftedTagAddr_lift (A : Algebra F D) (I : CheckIndex F D) (wa : LocalWidths F)
    {X : Type} {input : X ↪ Word} {k j : X → ℕ} {salt seed label delta : X → Word}
    (hk : ComputableInPolyTime k input encUnary) (hj : ComputableInPolyTime j input encUnary)
    (hs : ComputableInPolyTime salt input encBits) (hr : ComputableInPolyTime seed input encBits)
    (hl : ComputableInPolyTime label input encBits) (hd : ComputableInPolyTime delta input encBits) :
    ComputableInPolyTime (fun x => shiftedTagAddr A I (k x) (j x) (salt x) (seed x) (label x) (delta x))
      input encBits :=
  addr_lift .bit wa hk (bitsAppend (bitsAppend (bitsAppend (bitsAppend hs hr)
    (I.ppt.comp (hk.prod hj))) (xor_lift (A.parity.lift hk hl) (const [true]))) (A.labAdd.lift hk hl hd))

def shiftedTagCheck (sid : Sid) (R : ReadFields F sid) (A : Algebra F D) (B : Crypto F D T)
    (I : CheckIndex F D) (k j : ℕ) (salt seed label delta tags : Word) (hist : List Word) : Bool :=
  let v := xor (A.parity.run (k,label)) [true]
  checkBit B k (tagAt tags v j) (readLocal sid R k hist (shiftedTagAddr A I k j salt seed label delta))

theorem shiftedTagCheck_lift (sid : Sid) (R : ReadFields F sid) (A : Algebra F D) (B : Crypto F D T)
    (I : CheckIndex F D) (wa : LocalWidths F)
    {X : Type} {input : X ↪ Word} {k j : X → ℕ} {salt seed label delta tags : X → Word} {hist : X → List Word}
    (hk : ComputableInPolyTime k input encUnary) (hj : ComputableInPolyTime j input encUnary)
    (hs : ComputableInPolyTime salt input encBits) (hr : ComputableInPolyTime seed input encBits)
    (hl : ComputableInPolyTime label input encBits) (hd : ComputableInPolyTime delta input encBits)
    (ht : ComputableInPolyTime tags input encBits) (hh : ComputableInPolyTime hist input (encList encBits)) :
    ComputableInPolyTime
      (fun x => shiftedTagCheck sid R A B I (k x) (j x) (salt x) (seed x) (label x) (delta x) (tags x) (hist x))
      input encBool :=
  checkBit_lift B hk (tagAt_lift hj ht (xor_lift (A.parity.lift hk hl) (const [true])))
    (readLocal_lift sid R hk hh (shiftedTagAddr_lift A I wa hk hj hs hr hl hd))

theorem shiftedTagCheck_exact (sid : Sid) (R : ReadFields F sid) (A : Algebra F D) (B : Crypto F D T)
    (I : CheckIndex F D) (k : ℕ) (j : (F k).Check) (salt : (F k).Salt) (seed : (F k).Seed)
    (label delta : (F k).L) (tags : (F k).Check → ZMod 2 → ZMod 2) (t : List (Entry (F k))) :
    shiftedTagCheck sid R A B I k ((D k).checks j).val (word (F k).saltCode salt) (word (F k).seedCode seed)
      (word (F k).labCode label) (word (F k).labCode delta) (word (tagVector (F k) (D k)) tags) (t.map (entry sid)) =
    decide (tags j ((F k).π label + 1) =
      (table (R.fallback k) t).bit salt seed j ((F k).π label + 1) (label + delta)) := by
  have h1 : [true] = word zmod2Code 1 := rfl
  simp only [shiftedTagCheck,h1,A.parity.exact,xor_word,tagAt_exact,shiftedTagAddr_exact,readLocal_exact]
  exact checkBit_exact B k (tags j ((F k).π label + 1))
    ((table (R.fallback k) t).bit salt seed j ((F k).π label + 1) (label + delta))

end EchoOT.BatchOT.Global.M6SimQPTExplicit
