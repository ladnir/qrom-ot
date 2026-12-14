import EchoOT.BatchOT.Global.M6HonestQPTRowNative

/-! Sender packet construction from the staged row answers. -/

noncomputable section
set_option backward.isDefEq.respectTransparency false
namespace EchoOT.BatchOT.Global.M6HonestQPTField

open Cslib Cslib.Crypto.Protocols.UC Cslib.Crypto.Protocols.UC.Quantum
open Turing.MultiTapeTM ComputableInPolyTime
open EchoOT.BatchOT EchoOT.BatchOTq M6NetworkPorts M6HonestQPTState

variable {F : ℕ → Params} {D : ∀ k, M6NetworkCodecs.Fields (F k)} {T : ∀ k, TapeFields (F k)}

private theorem twoWords {X : Type} (c : BitCode X) (x : Fin 2 → X) :
    word (c.pi 2) x = word c (x 0) ++ word c (x 1) := by
  rw [M6SimQPT.packed_vector]
  have h : List.finRange 2 = [0,1] := by decide
  rw [h]
  simp

/-- Two opened keys, with the F answers obtained after computing the H-dependent pads. -/
def senderKeys (A : Algebra F D) (B : Crypto F D T) (k : ℕ) (t f0 f1 : Word) : Word :=
  A.keyAdd.run (k,t,B.keyOut.run (k,f0)) ++ A.keyAdd.run (k,t,B.keyOut.run (k,f1))

theorem senderKeys_exact (A : Algebra F D) (B : Crypto F D T) (k : ℕ)
    (bank : (F k).Table) (K : (F k).Flight1) (i : (F k).Row) :
    let arg (b : ZMod 2) := (K i).2 (b+1) + bank.addrH i b (K i).1 ((K i).2 b)
    senderKeys A B k (word (F k).keyCode (K i).1)
      (mainWord (F k) .addrF (bank.addrF i 0 (arg 0))) (mainWord (F k) .addrF (bank.addrF i 1 (arg 1))) =
        word ((F k).keyCode.pi 2) (Sender.key bank K i) := by
  dsimp only [senderKeys]
  rw [twoWords, B.keyOut_exact, B.keyOut_exact]
  exact congrArg₂ List.append (openedKey_exact A k (K i).1 (K i).2 0 (bank.addrF i) (bank.addrH i))
    (openedKey_exact A k (K i).1 (K i).2 1 (bank.addrF i) (bank.addrH i))

theorem senderKeys_lift (A : Algebra F D) (B : Crypto F D T)
    {α : Type} {input : α ↪ Word} {k : α → ℕ} {t f0 f1 : α → Word}
    (hk : ComputableInPolyTime k input encUnary) (ht : ComputableInPolyTime t input encBits)
    (h0 : ComputableInPolyTime f0 input encBits) (h1 : ComputableInPolyTime f1 input encBits) :
    ComputableInPolyTime (fun x => senderKeys A B (k x) (t x) (f0 x) (f1 x)) input encBits :=
  bitsAppend (A.keyAdd.lift hk ht (B.keyOut.ppt.comp (hk.prod h0)))
    (A.keyAdd.lift hk ht (B.keyOut.ppt.comp (hk.prod h1)))

def senderCipher (A : Algebra F D) (B : Crypto F D T) (k : ℕ)
    (setup shared keys label odd d0 d1 coins : Word) : Word :=
  B.encrypt.run (k,setup,shared,keys,label ++ A.labAdd.run (k,label,odd),d0 ++ d1,coins)

theorem senderCipher_exact (A : Algebra F D) (B : Crypto F D T) (k : ℕ)
    (bank : (F k).Table) (s : SendCoins (F k)) (K : (F k).Flight1) (i : (F k).Row) :
    senderCipher A B k (mainWord (F k) .setupRow (bank.setup i))
      (mainWord (F k) .setupShared bank.shared) (word ((F k).keyCode.pi 2) (Sender.key bank K i))
      (word (F k).labCode (s.r i)) (word (F k).labCode s.Δ₀.val)
      (word (F k).offsetCode s.D₀) (word (F k).offsetCode s.D₁) (word (T k).encryption (s.enc i)) =
      word (F k).rowCtCode ((Sender.packet bank s K).2.2.2 i) := by
  have hlabels : word ((F k).labCode.pi 2) (fun a : ZMod 2 => s.r i + a • s.Δ₀.val) =
      word (F k).labCode (s.r i) ++ word (F k).labCode (s.r i + s.Δ₀.val) := by
    rw [twoWords]
    change word _ (s.r i + (0 : ZMod 2) • s.Δ₀.val) ++ word _ (s.r i + (1 : ZMod 2) • s.Δ₀.val) = _
    rw [zero_smul,add_zero,one_smul]
  have hoff : word ((F k).offsetCode.pi 2) ((F k).offset s.D₀ s.D₁) =
      word (F k).offsetCode s.D₀ ++ word (F k).offsetCode s.D₁ := by
    have hn : (1 : ZMod 2) ≠ 0 := by decide
    rw [twoWords]
    change word _ ((F k).offset s.D₀ s.D₁ 0) ++ word _ ((F k).offset s.D₀ s.D₁ 1) = _
    simp [Params.offset,hn]
  rw [senderCipher,A.labAdd.exact,← hlabels,← hoff,B.encrypt_exact]
  rfl

theorem senderCipher_lift (A : Algebra F D) (B : Crypto F D T)
    {α : Type} {input : α ↪ Word} {k : α → ℕ} {a d pk z odd d0 d1 c : α → Word}
    (hk : ComputableInPolyTime k input encUnary) (ha : ComputableInPolyTime a input encBits)
    (hd : ComputableInPolyTime d input encBits) (hp : ComputableInPolyTime pk input encBits)
    (hz : ComputableInPolyTime z input encBits) (ho : ComputableInPolyTime odd input encBits)
    (h0 : ComputableInPolyTime d0 input encBits) (h1 : ComputableInPolyTime d1 input encBits)
    (hc : ComputableInPolyTime c input encBits) :
    ComputableInPolyTime (fun x => senderCipher A B (k x) (a x) (d x) (pk x) (z x) (odd x)
      (d0 x) (d1 x) (c x)) input encBits :=
  B.encrypt.ppt.comp (hk.prod (ha.prod (hd.prod (hp.prod
    ((bitsAppend hz (A.labAdd.lift hk hz ho)).prod ((bitsAppend h0 h1).prod hc))))))

end EchoOT.BatchOT.Global.M6HonestQPTField
