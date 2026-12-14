import EchoOT.BatchOT.Global.M6SimQPTExplicitResponseSecond
import EchoOT.BatchOT.Global.M6SimQPTExplicitCipherRow

/-! # Packed row encryption and check tags for the simulator response -/

noncomputable section
set_option backward.isDefEq.respectTransparency false
namespace EchoOT.BatchOT.Global.M6SimQPTExplicit

open Cslib Cslib.Crypto.Protocols.UC.Quantum
open EchoOT.BatchOTq Compact Receiver.Glue Receiver.HiddenSpike M6NetworkCodecs M6NetworkPorts
open M6HonestQPTAddrWord M6HonestQPTSender M6HonestQPTField M6HonestQPTOrder M6HonestQPTReadWord
open M6HonestQPTFirst (LocalWidths setupAddr setupAddr_exact setupAddr_lift readLocal readLocal_exact readLocal_lift)
open M6HonestQPTFrame (FieldWidths tapeRow tapeRow_exact tapeRow_lift)
open M6PartyUniform (blockAt ofFn_block)
open M6HonestQPTState (TapeFields rows)
open M6HonestQPTRecord (entry)
open M6HonestQPTSparse (Entry table)
open M6HonestQPTTags (CheckIndex)
open M6SimQPT (both pairWithKnown pairWithKnown_ppt tagsWord_exact)
open Turing.MultiTapeTM ComputableInPolyTime

variable {Sid : Type} [Session Sid] {F : ℕ → Params} {D : ∀ k, Fields (F k)} {T : ∀ k, TapeFields (F k)}
  (sid : Sid) (R : ReadFields F sid) (A : Algebra F D) (B : Crypto F D T) (I : CheckIndex F D)

def responseRow (k j : ℕ) (keys labels seed d0 d1 coins : List Bool) (hist : List (List Bool)) :
    List Bool :=
  let raw := readLocal sid R k hist
  let opened (b : Bool) := raw (fAddr sid R A B k j keys [b] hist)
  senderCipher A B k (raw (setupAddr (F k) j)) (raw (M6HonestQPTTags.shared (F k)))
    (senderKeys A B k (firstKey (F k) keys j) (opened false) (opened true))
    (tapeRow (F k).labCode labels j)
    (B.tweak.run (k,raw (M6HonestQPTTags.tweak (F k) seed))) d0 d1 (tapeRow (T k).encryption coins j)

theorem responseRow_exact (k : ℕ) (j : (F k).Row) (K : (F k).Flight1)
    (r : (F k).Row → (F k).L) (ρ : (F k).Seed) (ξ : RCoin (F k)) (t : List (Entry (F k))) :
    responseRow sid R A B k ((F k).rowEnum j).val (word (flight1Code (F k)) K)
      (word (rows (F k) (F k).labCode) r) (word (F k).seedCode ρ)
      (word (F k).offsetCode ξ.1) (word (F k).offsetCode ξ.2.1)
      (word (rows (F k) (T k).encryption) ξ.2.2) (t.map (entry sid)) =
    word (F k).rowCtCode (univCt (table (R.fallback k) t) K r ρ ξ.1 ξ.2.1 ξ.2.2 j) := by
  dsimp only [responseRow]
  have h0 : word zmod2Code 0 = [false] := by decide
  have h1 : word zmod2Code 1 = [true] := by decide
  have hS : M6HonestQPTTags.shared (F k) = addrWord (⟨.setupShared,()⟩ : (F k).Addr) :=
    addr_exact _ _ _
  have hT : M6HonestQPTTags.tweak (F k) (word (F k).seedCode ρ) =
      addrWord (⟨.tweakExp,ρ⟩ : (F k).Addr) := addr_exact _ _ _
  rw [← h0,← h1]
  simp only [firstKey_exact,fAddr_exact,setupAddr_exact,hS,hT,readLocal_exact,tapeRow_exact,B.tweak_exact]
  erw [senderKeys_exact]
  exact receiver_cipher_exact A B k (table (R.fallback k) t) K r ρ ξ j

def responseTag (k j : ℕ) (salt seed labels opposite : List Bool) (hist : List (List Bool)) :
    List Bool :=
  let x := checkLabel sid R A B I k j seed labels hist
  let known := B.bitOut.run (k,readLocal sid R k hist (checkAddress sid R A B I k j salt seed labels hist))
  pairWithKnown (A.parity.run (k,x)) known (M6HonestQPTFrame.slice opposite j 1)

theorem responseTag_exact (k : ℕ) (j : (F k).Check) (r : (F k).Row → (F k).L)
    (η : (F k).Salt) (ρ : (F k).Seed) (o : (F k).Check → ZMod 2) (t : List (Entry (F k))) :
    responseTag sid R A B I k ((D k).checks j).val (word (F k).saltCode η)
      (word (F k).seedCode ρ) (word (rows (F k) (F k).labCode) r)
      (word (M6SimQPT.checks (F k) (D k) zmod2Code) o) (t.map (entry sid)) =
    word (both zmod2Code) (tagsO r η (table (R.fallback k) t) o ρ j) := by
  have hs : M6HonestQPTFrame.slice (word (M6SimQPT.checks (F k) (D k) zmod2Code) o)
      ((D k).checks j).val 1 = word zmod2Code (o j) := by
    let u := fun n => zmod2Code.enc (o ((D k).checks.symm n))
    have he : blockAt 1 (List.ofFn (BitCode.unblock u)) ((D k).checks j).val =
        List.ofFn (zmod2Code.enc (o j)) := by
      rw [← ofFn_block _ ((D k).checks j),BitCode.block_unblock]
      simp only [u,Equiv.symm_apply_apply]
    rw [show word (M6SimQPT.checks (F k) (D k) zmod2Code) o = List.ofFn (BitCode.unblock u) from rfl]
    simpa only [blockAt,Nat.mul_one,M6HonestQPTFrame.slice,word,Function.Embedding.coeFn_mk] using he
  simp only [responseTag,checkLabel_exact,checkAddress_exact,readLocal_exact,B.bitOut_exact,hs]
  exact tagsWord_exact A k r η (table (R.fallback k) t) ρ o j
variable {X : Type} {i : X ↪ List Bool} {k j : X → ℕ}
  {keys labels seed salt d0 d1 coins opposite : X → List Bool} {hist : X → List (List Bool)}
  (w : FieldWidths F D T) (wa : LocalWidths F)

include w wa in
theorem responseRow_ppt (hk : ComputableInPolyTime k i encUnary) (hj : ComputableInPolyTime j i encUnary)
    (hx : ComputableInPolyTime keys i encBits) (hl : ComputableInPolyTime labels i encBits)
    (hs : ComputableInPolyTime seed i encBits) (hd0 : ComputableInPolyTime d0 i encBits)
    (hd1 : ComputableInPolyTime d1 i encBits) (hc : ComputableInPolyTime coins i encBits)
    (hh : ComputableInPolyTime hist i (encList encBits)) :
    ComputableInPolyTime (fun x => responseRow sid R A B (k x) (j x) (keys x) (labels x) (seed x)
      (d0 x) (d1 x) (coins x) (hist x)) i encBits := by
  have raw {c : X → List Bool} (h : ComputableInPolyTime c i encBits) := readLocal_lift sid R hk hh h
  have hf (b : Bool) := raw (fAddr_lift sid R A B w wa hk hj hx (const [b]) hh)
  have ht := B.tweak.ppt.comp (hk.prod (raw (addr_lift .tweakExp wa hk hs)))
  exact senderCipher_lift A B hk (raw (setupAddr_lift w wa hk hj))
    (raw (addr_lift .setupShared wa hk (const []))) (senderKeys_lift A B hk (firstKey_lift w hk hj hx) (hf false) (hf true))
    (tapeRow_lift w.label hk hj hl) ht hd0 hd1 (tapeRow_lift w.encryption hk hj hc)

include w wa in
theorem responseTag_ppt (hk : ComputableInPolyTime k i encUnary) (hj : ComputableInPolyTime j i encUnary)
    (he : ComputableInPolyTime salt i encBits) (hs : ComputableInPolyTime seed i encBits)
    (hl : ComputableInPolyTime labels i encBits) (ho : ComputableInPolyTime opposite i encBits)
    (hh : ComputableInPolyTime hist i (encList encBits)) :
    ComputableInPolyTime (fun x => responseTag sid R A B I (k x) (j x) (salt x) (seed x) (labels x)
      (opposite x) (hist x)) i encBits := by
  have hx := checkLabel_ppt sid R A B I w wa hk hj hs hl hh
  have ha := checkAddress_ppt sid R A B I w wa hk hj he hs hl hh
  exact pairWithKnown_ppt (A.parity.lift hk hx) (B.bitOut.ppt.comp (hk.prod (readLocal_lift sid R hk hh ha)))
    (M6HonestQPTFrame.slice_lift ho hj (const 1))

end EchoOT.BatchOT.Global.M6SimQPTExplicit
