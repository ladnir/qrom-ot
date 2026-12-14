import EchoOT.BatchOT.Global.M6HonestQPTFrameTags
import EchoOT.BatchOT.Global.M6HonestQPTOrder

/-! Generate the actual canonical main-table address from packed fields. -/

noncomputable section
set_option backward.isDefEq.respectTransparency false
namespace EchoOT.BatchOT.Global.M6HonestQPTAddrWord

open Cslib Cslib.Quantum Cslib.Crypto.Protocols.UC Cslib.Crypto.Protocols.UC.Quantum
open Turing.MultiTapeTM ComputableInPolyTime
open EchoOT.BatchOT EchoOT.BatchOTq M6NetworkPorts M6HonestQPTFrame

def header (d : Dom) : Word := M6PartyUniform.tagWord (addrDomIdx d)

def addr (P : Params) (d : Dom) (input : Word) : Word :=
  tag (header d) input (bits P.Addr)

theorem addr_exact (P : Params) (d : Dom) (input : P.In d) :
    addr P d (word (inCode P d) input) = M6HonestQPTOrder.addrWord ⟨d,input⟩ := by
  change _ = List.ofFn ((BitCode.taggedBy addrDomEquiv (inCode P)).enc ⟨d,input⟩)
  rw [BitCode.taggedBy_enc,List.ofFn_fin_append,M6PartyUniform.ofFn_padBits]
  · have hw : bits P.Addr = 3 + BitCode.supWidth addrDomEquiv (inCode P) := rfl
    simp [addr,tag,header,M6PartyUniform.tagWord,addrDomEquiv,word,hw]
  · exact BitCode.le_supWidth _ _ _

theorem addr_lift {F : ℕ → Params} (d : Dom)
    (width : ComputableInPolyTime (fun k => bits (F k).Addr) encUnary encUnary)
    {α : Type} {input : α ↪ Word} {k : α → ℕ} {payload : α → Word}
    (hk : ComputableInPolyTime k input encUnary) (hp : ComputableInPolyTime payload input encBits) :
    ComputableInPolyTime (fun x => addr (F (k x)) d (payload x)) input encBits :=
  tag_ppt (ComputableInPolyTime.const (header d)) hp (width.comp hk)

theorem f_exact {P : Params} (i : P.Row) (a : ZMod 2) (z : P.Pad) :
    addr P .addrF (word (rowCode P) i ++ word zmod2Code a ++ word P.padCode z) =
      M6HonestQPTOrder.addrWord (⟨.addrF,(i,a,z)⟩ : P.Addr) := by
  rw [← addr_exact P .addrF (i,a,z)]
  simp [inCode,M6PartyUniform.word_prod,List.append_assoc]

theorem h_exact {P : Params} (i : P.Row) (a : ZMod 2) (t : P.Key) (z : P.Pad) :
    addr P .addrH (word (rowCode P) i ++ word zmod2Code a ++ word P.keyCode t ++ word P.padCode z) =
      M6HonestQPTOrder.addrWord (⟨.addrH,(i,a,t,z)⟩ : P.Addr) := by
  rw [← addr_exact P .addrH (i,a,t,z)]
  simp [inCode,M6PartyUniform.word_prod,List.append_assoc]

theorem tag_exact {P : Params} (salt : P.Salt) (seed : P.Seed) (j : P.Check)
    (b : ZMod 2) (x : P.L) :
    addr P .bit (word P.saltCode salt ++ word P.seedCode seed ++ word P.checkCode j ++
      word zmod2Code b ++ word P.labCode x) =
      M6HonestQPTOrder.addrWord (⟨.bit,(salt,seed,j,b,x)⟩ : P.Addr) := by
  rw [← addr_exact P .bit (salt,seed,j,b,x)]
  simp [inCode,M6PartyUniform.word_prod,List.append_assoc]

theorem out_exact {P : Params} (salt : P.OutSalt) (j : Fin P.n) (b : ZMod 2) (x : P.L) :
    addr P .out (word P.outSaltCode salt ++ word (outIxCode P) j ++ word zmod2Code b ++ word P.labCode x) =
      M6HonestQPTOrder.addrWord (⟨.out,(salt,j,b,x)⟩ : P.Addr) := by
  rw [← addr_exact P .out (salt,j,b,x)]
  simp [inCode,M6PartyUniform.word_prod,List.append_assoc]

end EchoOT.BatchOT.Global.M6HonestQPTAddrWord
