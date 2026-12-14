import EchoOT.BatchOT.Global.M6HonestQPTPrimitives

/-! The complete deterministic row operations surrounding the main-table reads. -/

noncomputable section
set_option backward.isDefEq.respectTransparency false
namespace EchoOT.BatchOT.Global.M6HonestQPTField

open Cslib Cslib.Crypto.Protocols.UC Cslib.Crypto.Protocols.UC.Quantum
open Turing.MultiTapeTM ComputableInPolyTime
open EchoOT.BatchOT EchoOT.BatchOTq M6NetworkPorts M6HonestQPTState

variable {F : ℕ → Params} {D : ∀ k, M6NetworkCodecs.Fields (F k)} {T : ∀ k, TapeFields (F k)}

/-- Receiver first-flight row from the actual setup, F and H answers. -/
def receiverFirstRow (A : Algebra F D) (B : Crypto F D T) (k : ℕ)
    (setup coins b z d f h : Word) : Word :=
  hiddenRow A k b (B.pubKey.run (k,setup,coins)) (B.keyOut.run (k,f)) z d (B.padOut.run (k,h))

theorem receiverFirstRow_exact (A : Algebra F D) (B : Crypto F D T) (k : ℕ)
    (bank : (F k).Table) (r : RecvCoins (F k)) (i : (F k).Row) :
    let bit := r.b i
    let t := Receiver.key bank r i - bank.addrF i bit (r.z i)
    receiverFirstRow A B k (mainWord (F k) .setupRow (bank.setup i)) (word (T k).keygen (r.key i))
      (word zmod2Code bit) (word (F k).padCode (r.z i)) (word (F k).padCode (r.d i))
      (mainWord (F k) .addrF (bank.addrF i bit (r.z i)))
      (mainWord (F k) .addrH (bank.addrH i bit t (r.d i))) =
      word ((F k).keyCode.prod ((F k).padCode.pi 2)) (Receiver.flight1 bank r i) := by
  simp only [receiverFirstRow,B.pubKey_exact,B.keyOut_exact,B.padOut_exact,Receiver.key]
  exact hiddenRow_exact A k (bank.addrF i) (bank.addrH i) (r.b i)
    ((F k).pubKey (bank.setup i) (r.key i)) (r.z i) (r.d i)

theorem receiverFirstRow_lift (A : Algebra F D) (B : Crypto F D T)
    {α : Type} {input : α ↪ Word} {k : α → ℕ} {setup coins b z d f h : α → Word}
    (hk : ComputableInPolyTime k input encUnary) (hs : ComputableInPolyTime setup input encBits)
    (hc : ComputableInPolyTime coins input encBits) (hb : ComputableInPolyTime b input encBits)
    (hz : ComputableInPolyTime z input encBits) (hd : ComputableInPolyTime d input encBits)
    (hf : ComputableInPolyTime f input encBits) (hh : ComputableInPolyTime h input encBits) :
    ComputableInPolyTime (fun x => receiverFirstRow A B (k x) (setup x) (coins x) (b x)
      (z x) (d x) (f x) (h x)) input encBits :=
  hiddenRow_lift A hk hb (B.pubKey.ppt.comp (hk.prod (hs.prod hc))) (B.keyOut.ppt.comp (hk.prod hf))
    hz hd (B.padOut.ppt.comp (hk.prod hh))

/-- Receiver label recovery combines one row decryption with the tweak. -/
def receiverDecodedRow (A : Algebra F D) (B : Crypto F D T) (k : ℕ)
    (setup coins ct b offset tweak : Word) : Word :=
  addMasked A k (B.decrypt.run (k,setup,coins,ct,b,offset)) b (B.tweak.run (k,tweak))

theorem receiverDecodedRow_exact (A : Algebra F D) (B : Crypto F D T) (k : ℕ)
    (bank : (F k).Table) (r : RecvCoins (F k)) (ρ : (F k).Seed) (p : (F k).Packet) (i : (F k).Row) :
    receiverDecodedRow A B k (mainWord (F k) .setupShared bank.shared)
      (word (T k).keygen (r.key i)) (word (F k).rowCtCode (p.2.2.2 i)) (word zmod2Code (r.b i))
      (word (F k).offsetCode ((F k).offset p.2.1 p.2.2.1 (r.b i)))
      (mainWord (F k) .tweakExp (bank ⟨.tweakExp,ρ⟩)) =
      word (F k).labCode (Receiver.labels bank r ρ p i) := by
  simp only [receiverDecodedRow,B.decrypt_exact,B.tweak_exact]
  exact receiverLabel_exact A k bank r ρ p i

theorem receiverDecodedRow_lift (A : Algebra F D) (B : Crypto F D T)
    {α : Type} {input : α ↪ Word} {k : α → ℕ} {setup coins ct b off tweak : α → Word}
    (hk : ComputableInPolyTime k input encUnary) (hs : ComputableInPolyTime setup input encBits)
    (hc : ComputableInPolyTime coins input encBits) (hct : ComputableInPolyTime ct input encBits)
    (hb : ComputableInPolyTime b input encBits) (ho : ComputableInPolyTime off input encBits)
    (ht : ComputableInPolyTime tweak input encBits) :
    ComputableInPolyTime (fun x => receiverDecodedRow A B (k x) (setup x) (coins x) (ct x) (b x)
      (off x) (tweak x)) input encBits :=
  addMasked_lift A hk (B.decrypt.ppt.comp (hk.prod (hs.prod (hc.prod (hct.prod (hb.prod ho))))))
    hb (B.tweak.ppt.comp (hk.prod ht))

end EchoOT.BatchOT.Global.M6HonestQPTField
