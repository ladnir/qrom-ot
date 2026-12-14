import EchoOT.BatchOT.Global.M6HonestQPTTapePPT
import EchoOT.BatchOT.Global.M6HonestQPTPlace
import EchoOT.BatchOT.Global.M6HonestQPTRowNative

/-! Actual word programs for the first flight's two dependency tables and output row. -/

noncomputable section
set_option backward.isDefEq.respectTransparency false
namespace EchoOT.BatchOT.Global.M6HonestQPTFirst

open Cslib Cslib.Quantum Cslib.Crypto.Protocols.UC Cslib.Crypto.Protocols.UC.Quantum
open EchoOT.BatchOT EchoOT.BatchOTq M6NetworkCodecs M6HonestQPTState M6NetworkPorts
open M6HonestQPTFrame (recvBit recvKey recvPad recvBit_exact recvKey_exact recvPad_exact FieldWidths
  recvBit_lift recvKey_lift recvPad_lift)
open M6HonestQPTAddrWord M6HonestQPTReadWord M6HonestQPTField
open M6HonestQPTRecord M6HonestQPTSparse M6HonestQPTOrder
open Turing.MultiTapeTM ComputableInPolyTime

variable {Sid : Type} [Session Sid] {F : ℕ → Params}
  {D : ∀ k, Fields (F k)} {T : ∀ k, TapeFields (F k)}

def readLocal (sid : Sid) (R : ReadFields F sid) (k : ℕ) (t : List Word) (localAddr : Word) : Word :=
  let key := place sid .main (GlobalLayout.addressBits (F k) Sid) localAddr
  value (GlobalLayout.addressBits (F k) Sid) (F k).w key (R.fallbackWord k key) t

theorem readLocal_exact (sid : Sid) (R : ReadFields F sid) (k : ℕ) (t : List (Entry (F k))) (x : (F k).Addr) :
    readLocal sid R k (t.map (entry sid)) (addrWord x) =
      mainWord (F k) x.1 (table (R.fallback k) t x) := by
  unfold readLocal
  dsimp only
  rw [place_main_exact,R.fallback_exact,value_exact]
  rfl

theorem readLocal_lift (sid : Sid) (R : ReadFields F sid) {α : Type} {input : α ↪ Word}
    {k : α → ℕ} {t : α → List Word} {x : α → Word}
    (hk : ComputableInPolyTime k input encUnary)
    (ht : ComputableInPolyTime t input (encList encBits)) (hx : ComputableInPolyTime x input encBits) :
    ComputableInPolyTime (fun a => readLocal sid R (k a) (t a) (x a)) input encBits := by
  let ha := R.addressWidth.comp hk
  let hkey := place_lift sid .main ha hx
  exact value_lift ha (R.nativeWidth.comp hk) hkey (R.fallback_ppt.comp (hk.prod hkey)) ht

def rowWord (P : Params) (j : ℕ) : Word := index (Nat.clog 2 (Fintype.card P.Row)) j

def setupAddr (P : Params) (j : ℕ) : Word := addr P .setupRow (rowWord P j)

def fAddr (k j : ℕ) (tape : Word) : Word :=
  addr (F k) .addrF (rowWord (F k) j ++ recvBit (F k) tape j ++ recvPad (T k) tape j false)

theorem setupAddr_exact (P : Params) (i : P.Row) :
    setupAddr P (P.rowEnum i).val = addrWord (⟨.setupRow,i⟩ : P.Addr) := by
  rw [setupAddr,rowWord,rowIndex_exact]
  exact addr_exact P .setupRow i

theorem fAddr_exact (k : ℕ) (r : RecvCoins (F k)) (i : (F k).Row) :
    fAddr (T := T) k ((F k).rowEnum i).val (word (recvCoins (F k) (T k) (D k)) r) =
      addrWord (⟨.addrF,(i,r.b i,r.z i)⟩ : (F k).Addr) := by
  rw [fAddr,rowWord,rowIndex_exact,recvBit_exact,recvPad_exact]
  exact f_exact i (r.b i) (r.z i)

def blindedWord (sid : Sid) (R : ReadFields F sid) (A : Algebra F D) (B : Crypto F D T)
    (k j : ℕ) (tape : Word) (t : List Word) : Word :=
  A.keySub.run (k,
    B.pubKey.run (k,readLocal sid R k t (setupAddr (F k) j),recvKey (T k) tape j),
    B.keyOut.run (k,readLocal sid R k t (fAddr (T := T) k j tape)))

def hAddr (sid : Sid) (R : ReadFields F sid) (A : Algebra F D) (B : Crypto F D T)
    (k j : ℕ) (tape : Word) (t : List Word) : Word :=
  addr (F k) .addrH (rowWord (F k) j ++ recvBit (F k) tape j ++
    blindedWord sid R A B k j tape t ++ recvPad (T k) tape j true)

theorem hAddr_exact (sid : Sid) (R : ReadFields F sid) (A : Algebra F D) (B : Crypto F D T)
    (k : ℕ) (r : RecvCoins (F k)) (i : (F k).Row) (t : List (Entry (F k))) :
    let bank := table (R.fallback k) t
    let blinded := Receiver.key bank r i - bank.addrF i (r.b i) (r.z i)
    hAddr sid R A B k ((F k).rowEnum i).val (word (recvCoins (F k) (T k) (D k)) r) (t.map (entry sid)) =
      addrWord (⟨.addrH,(i,r.b i,blinded,r.d i)⟩ : (F k).Addr) := by
  simp only [hAddr,blindedWord,rowWord,rowIndex_exact,recvBit_exact,recvPad_exact,recvKey_exact,
    setupAddr_exact,fAddr_exact,readLocal_exact,B.pubKey_exact,B.keyOut_exact,A.keySub.exact]
  exact h_exact i _ _ _

def outputRow (sid : Sid) (R : ReadFields F sid) (A : Algebra F D) (B : Crypto F D T)
    (k j : ℕ) (tape : Word) (t : List Word) : Word :=
  receiverFirstRow A B k (readLocal sid R k t (setupAddr (F k) j)) (recvKey (T k) tape j)
    (recvBit (F k) tape j) (recvPad (T k) tape j false) (recvPad (T k) tape j true)
    (readLocal sid R k t (fAddr (T := T) k j tape)) (readLocal sid R k t (hAddr sid R A B k j tape t))

theorem outputRow_exact (sid : Sid) (R : ReadFields F sid) (A : Algebra F D) (B : Crypto F D T)
    (k : ℕ) (r : RecvCoins (F k)) (i : (F k).Row) (t : List (Entry (F k))) :
    outputRow sid R A B k ((F k).rowEnum i).val (word (recvCoins (F k) (T k) (D k)) r) (t.map (entry sid)) =
      word ((F k).keyCode.prod ((F k).padCode.pi 2)) (Receiver.flight1 (table (R.fallback k) t) r i) := by
  simp only [outputRow,hAddr_exact,setupAddr_exact,fAddr_exact,recvKey_exact,recvBit_exact,recvPad_exact,
    readLocal_exact]
  exact receiverFirstRow_exact A B k (table (R.fallback k) t) r i

end EchoOT.BatchOT.Global.M6HonestQPTFirst
