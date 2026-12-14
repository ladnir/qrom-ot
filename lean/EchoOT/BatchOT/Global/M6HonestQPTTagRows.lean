import EchoOT.BatchOT.Global.M6HonestQPTPayloadActivationPPT

/-! Check-column words and exact inner products shared by response and confirmation. -/

noncomputable section
set_option backward.isDefEq.respectTransparency false
namespace EchoOT.BatchOT.Global.M6HonestQPTTags

open Cslib Cslib.Crypto.Protocols.UC.Quantum
open EchoOT.BatchOT EchoOT.BatchOTq M6NetworkPorts M6NetworkCodecs M6HonestQPTState
open M6HonestQPTField M6HonestQPTReadWord M6HonestQPTAddrWord M6HonestQPTRecord M6HonestQPTSparse M6HonestQPTOrder
open M6HonestQPTFirst (rowWord rowWord_lift LocalWidths readLocal readLocal_exact readLocal_lift)
open M6HonestQPTFrame (FieldWidths tapeRow tapeRow_exact tapeRow_lift slice)
open Turing.MultiTapeTM ComputableInPolyTime

variable {Sid : Type} [Session Sid] {F : ℕ → Params}
  {D : ∀ k, Fields (F k)} {T : ∀ k, TapeFields (F k)}

/-- The model's check-index codec can be independent of its iteration order. -/
structure CheckIndex (F : ℕ → Params) (D : ∀ k, Fields (F k)) where
  run : ℕ → ℕ → Word
  ppt : ComputableInPolyTime (fun p : ℕ × ℕ => run p.1 p.2) (encProd encUnary encUnary) encBits
  exact : ∀ k (j : (F k).Check), run k ((D k).checks j).val = word (F k).checkCode j

def expansion (P : Params) (s : Word) : Word := addr P .checkExp s
def tweak (P : Params) (s : Word) : Word := addr P .tweakExp s
def shared (P : Params) : Word := addr P .setupShared []

def columnAgg (A : Algebra F D) (B : Crypto F D T) (I : CheckIndex F D) (k j : ℕ) (exp labels : Word) : Word :=
  mixRows A k fun i => (B.column.run (k,exp,I.run k j,rowWord (F k) i),tapeRow (F k).labCode labels i)

theorem columnAgg_exact (A : Algebra F D) (B : Crypto F D T) (I : CheckIndex F D) (k : ℕ)
    (j : (F k).Check) (exp : (F k).CheckVal) (labels : (F k).Row → (F k).L) :
    columnAgg A B I k ((D k).checks j).val (mainWord (F k) .checkExp exp)
      (word (rows (F k) (F k).labCode) labels) =
      word (F k).labCode (mix ((F k).column exp j) labels) := by
  apply mixRows_exact
  intro i
  simp only [I.exact,rowWord,rowIndex_exact,B.column_exact,tapeRow_exact]

theorem columnAgg_lift (A : Algebra F D) (B : Crypto F D T) (I : CheckIndex F D)
    (w : FieldWidths F D T) {α : Type} {input : α ↪ Word}
    {k j : α → ℕ} {exp labels : α → Word}
    (hk : ComputableInPolyTime k input encUnary) (hj : ComputableInPolyTime j input encUnary)
    (he : ComputableInPolyTime exp input encBits) (hl : ComputableInPolyTime labels input encBits) :
    ComputableInPolyTime (fun a => columnAgg A B I (k a) (j a) (exp a) (labels a)) input encBits := by
  let p := ComputableInPolyTime.fst input encUnary
  let i := ComputableInPolyTime.snd input encUnary
  refine mixRows_lift A w.label w.rows hk
    (term := fun a i => (B.column.run (k a,exp a,I.run (k a) (j a),rowWord (F (k a)) i),
      tapeRow (F (k a)).labCode (labels a) i)) ?_
  exact (B.column.ppt.comp ((hk.comp p).prod ((he.comp p).prod
    (((I.ppt.comp (hk.prod hj)).comp p).prod (rowWord_lift w (hk.comp p) i))))).prod
      (tapeRow_lift w.label (hk.comp p) i (hl.comp p))

def deltaOut (A : Algebra F D) (B : Crypto F D T) (k : ℕ) (odd tw : Word) : Word :=
  A.labAdd.run (k,odd,B.tweak.run (k,tw))

theorem deltaOut_exact (A : Algebra F D) (B : Crypto F D T) (k : ℕ) (c : SendCoins (F k))
    (bank : (F k).Table) (ρ : (F k).Seed) :
    deltaOut A B k (word (F k).labCode c.Δ₀.val) (mainWord (F k) .tweakExp (bank ⟨.tweakExp,ρ⟩)) =
      word (F k).labCode (Sender.delta bank c ρ) := by
  simp only [deltaOut,B.tweak_exact,A.labAdd.exact,Sender.delta]
  rfl

def receiverTagAddr (A : Algebra F D) (B : Crypto F D T) (I : CheckIndex F D) (k j : ℕ)
    (salt seed exp labels : Word) : Word :=
  let y := columnAgg A B I k j exp labels
  addr (F k) .bit (salt ++ seed ++ I.run k j ++ A.parity.run (k,y) ++ y)

theorem receiverTagAddr_exact (A : Algebra F D) (B : Crypto F D T) (I : CheckIndex F D)
    (k : ℕ) (j : (F k).Check) (salt : (F k).Salt) (seed : (F k).Seed) (bank : (F k).Table)
    (labels : (F k).Row → (F k).L) :
    let x := mix (bank.columns seed j) labels
    receiverTagAddr A B I k ((D k).checks j).val (word (F k).saltCode salt) (word (F k).seedCode seed)
      (mainWord (F k) .checkExp (bank ⟨.checkExp,seed⟩)) (word (rows (F k) (F k).labCode) labels) =
      addrWord (⟨.bit,(salt,seed,j,(F k).π x,x)⟩ : (F k).Addr) := by
  dsimp only [receiverTagAddr]
  erw [columnAgg_exact A B I k j (bank ⟨.checkExp,seed⟩) labels, I.exact, A.parity.exact]
  exact tag_exact salt seed j _ _

def senderTagAddr (A : Algebra F D) (B : Crypto F D T) (I : CheckIndex F D) (k j : ℕ)
    (salt seed exp labels delta bit : Word) : Word :=
  let y := columnAgg A B I k j exp labels
  addr (F k) .bit (salt ++ seed ++ I.run k j ++ bit ++ lamWord A k delta bit y)

theorem senderTagAddr_exact (A : Algebra F D) (B : Crypto F D T) (I : CheckIndex F D)
    (k : ℕ) (j : (F k).Check) (c : SendCoins (F k)) (seed : (F k).Seed) (bank : (F k).Table) (v : ZMod 2) :
    let x := mix (bank.columns seed j) c.r
    senderTagAddr A B I k ((D k).checks j).val (word (F k).saltCode c.η) (word (F k).seedCode seed)
      (mainWord (F k) .checkExp (bank ⟨.checkExp,seed⟩)) (word (rows (F k) (F k).labCode) c.r)
      (word (F k).labCode (Sender.delta bank c seed)) (word zmod2Code v) =
      addrWord (⟨.bit,(c.η,seed,j,v,lam (F k).π (Sender.delta bank c seed) v x)⟩ : (F k).Addr) := by
  dsimp only [senderTagAddr]
  erw [columnAgg_exact A B I k j (bank ⟨.checkExp,seed⟩) c.r, I.exact, lamWord_exact]
  exact tag_exact c.η seed j _ _

end EchoOT.BatchOT.Global.M6HonestQPTTags
