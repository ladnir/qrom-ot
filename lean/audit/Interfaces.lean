import QromOT.Grouped.Certified
import QromOT.Efficiency.Execution.OneReadLink
import QromOT.Efficiency.Simulator.WordStage
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1600000
set_option synthInstance.maxSize 4096

/-! ## (a) X4/X5 closing lemma: a hosted closed machine is a QPT word test -/
namespace QromOT.BatchOT.Grouped.Lattice.Certified
open Cslib Cslib.Quantum Cslib.Crypto Cslib.Probability
open Cslib.Crypto.Protocols.UC Cslib.Crypto.Protocols.UC.Quantum
open QromOT.BatchOT.Global.CertifiedPrefix (closedWords emptyLend)
open Turing.MultiTapeTM

section Closed
variable {J : ℕ → Type} {L R : ∀ k, J k → Type} {O : ℕ → Type} [∀ k, Wires (O k)]
  {Z : DepQEnvironmentOn L R} {a : QuantumAdvice}
  {M : (k : ℕ) → Finset (Fin 0) → QMachine (O k) (fun _ : Empty => Empty)
    OracleSpec.empty (L k) (R k)}

theorem closed_test (boot : ∀ k, List Bool → ProbComp (M k ∅).State)
    (project : List Bool → List Bool)
    (h : (Z.linkInput M ∅ boot project).IsQPTWithAdvice closedWords emptyLend a) :
    ∃ T : ℕ → List Bool → Game, IsQPTWithAdvice a encBool T ∧
      ∀ k w, T k w = ({M k ∅ with init := boot k w} : QMachine _ _ _ _ _).run
        (Z k (project w)) (Z.init k (project w)) := sorry
end Closed

/-! ## (b) X1: compiled grouped codes over an abstract fetch -/
open QromOT.BatchOTq QromOT.BatchOT.Grouped.Shape QromOT.BatchOT.Grouped.Shape.Encoding
open QromOT.BatchOT.Global.SimQPT (WordStage)
open QromOT.BatchOT.Global.CertifiedNetworkPorts (word)
open FS.Growing FourWay

/-- The address word a fetch program receives: purpose tag, input code, zero padding
(`setupEntry` without the answer part). -/
def fetchWord (k : ℕ) (x : (shape k).Address) : List Bool :=
  List.ofFn ((@encoding Unit formatSession k).address.enc ((), x))

/-- The answer word a fetch program returns: the purpose's answer code, unpadded. -/
def valueWord (k : ℕ) (x : (shape k).Address) (v : (shape k).Value x) : List Bool :=
  word (answerCode k x.1) v

/-- A uniform word implementation of typed table reads over the operations `Op`, for the
index family `α` (parameter `κ a`; the index may carry a state word such as a seeded table). -/
structure Fetcher (Op : Type) [DecidableEq Op] {α : Type} (i : α ↪ List Bool) (κ : α → ℕ) where
  typed : ∀ a (x : (shape (κ a)).Address), FunctionOracleComp Op ((shape (κ a)).Value x)
  run : α × List Bool → FunctionOracleComp Op (List Bool)
  ppt : IsOraclePPTOn (encProd i encBits) encBits run
  exact : ∀ a x, run (a, fetchWord (κ a) x) = valueWord (κ a) x <$> typed a x

variable {Op : Type} [DecidableEq Op] {α : Type} {i : α ↪ List Bool} {κ : α → ℕ}
  (F : Fetcher Op i κ)

/-- Reindexing a fetcher along a polynomial-time map of indices. -/
def Fetcher.comap {β : Type} (j : β ↪ List Bool) (f : β → α)
    (hf : ComputableInPolyTime f j i) : Fetcher Op j (fun b => κ (f b)) where
  typed b x := F.typed (f b) x
  run p := F.run (f p.1, p.2)
  ppt := sorry
  exact b x := F.exact (f b) x

/-- The typed interpretation of a grouped code under a fetcher. -/
def Fetcher.interp (a : α) {β : Type} (p : (shape (κ a)).Code β) : FunctionOracleComp Op β :=
  ProbOracleComp.simulate (F.typed a) p

/-- A compiled family of grouped codes. -/
abbrev Compiled {Y : α → Type} (code : (a : α) → BitCode (Y a))
    (p : (a : α) → (shape (κ a)).Code (Y a)) :=
  WordStage (Op := Op) i code (fun a => F.interp a (p a))

/-- One fetch, compiled. -/
def Compiled.fetch (hκ : ComputableInPolyTime κ i encUnary) (d : Purpose)
    (x : (a : α) → (shape (κ a)).Input d)
    (hx : ComputableInPolyTime (fun a => word (inputCode (κ a) d) (x a)) i encBits) :
    Compiled F (fun a => answerCode (κ a) d) (fun a => Reads.fetch (shape (κ a)) d (x a)) := sorry

/-- Sequencing: the continuation is compiled over the index extended by the first result. -/
def Compiled.bind {Y Z : α → Type} {cy : (a : α) → BitCode (Y a)} {cz : (a : α) → BitCode (Z a)}
    {p : (a : α) → (shape (κ a)).Code (Y a)} (hp : Compiled F cy p)
    (q : (a : α) → Y a → (shape (κ a)).Code (Z a))
    (raw : α × List Bool → FunctionOracleComp Op (List Bool))
    (hraw : IsOraclePPTOn (encProd i encBits) encBits raw)
    (hex : ∀ a y, raw (a, word (cy a) y) = word (cz a) <$> F.interp a (q a y)) :
    Compiled F cz (fun a => p a >>= q a) := sorry

/-- A vector of compiled codes in index order (`Reads.vector`): the body is compiled over the
index extended by the unary position. -/
def Compiled.vector {Y : α → Type} (code : (a : α) → BitCode (Y a)) (m : α → ℕ)
    (hm : ComputableInPolyTime m i encUnary)
    (width : ComputableInPolyTime (fun a => (code a).width) i encUnary)
    (p : (a : α) → ℕ → (shape (κ a)).Code (Y a))
    (body : WordStage (Op := Op) (encProd i encUnary) (fun b : α × ℕ => code b.1)
      (fun b => F.interp b.1 (p b.1 b.2))) :
    Compiled F (fun a => (code a).pi (m a))
      (fun a => Reads.vector (m a) (fun j => p a j)) := sorry
end QromOT.BatchOT.Grouped.Lattice.Certified

/-! ## (c) W8b: the honest column test with the foreign table seeded -/
namespace QromOT.BatchOT.Grouped.Lattice.Certified.Seeded
open Cslib Cslib.Quantum Cslib.Crypto.Protocols.UC Cslib.Crypto.Protocols.UC.Quantum
open QromOT.BatchOTq QromOT.BatchOT.Grouped.Shape QromOT.BatchOT.Grouped.Shape.Encoding
open FS.Seeded
open scoped Classical
local notation "𝒰" => Cslib.Probability.PMF.uniformOfFintype
variable {P : Params} {S : Shape P} [∀ x, Nonempty (S.Value x)] [LocalCodec S.codec]
  {Sid : Type} [DecidableEq Sid] [Fintype Sid] (E : S.Encoding Sid) (sid : Sid)
  {W Ref : Type} [Wires W] [Fintype Ref] [DecidableEq Ref]
  {D D' : Type} [Fintype D] [Nonempty D] [Fintype D'] [Nonempty D']
  {H : D → S.Table} {G : D' → Base S Sid}
  [Nonempty P.OutSeed] [Nonempty S.codec.Random]
  [Nonempty {δ : P.L // P.π δ = 1}] [Nonempty P.Salt] [Nonempty P.Offset] [Nonempty P.OutSalt]
  [Nonempty S.D] (enc : ProbComp P.EncCoins) (key : ProbComp P.KeyCoins)

def honestAt (Y : E.CallerProgram W Bool) (ρ : Device W Ref) (fake : Bool) (B : Base S Sid) :
    Switch.View S :=
  Switch.mix (S.senderCoins enc).eval fun s => Switch.mix (S.receiverCoins key).eval fun r =>
    Switch.initial r (S.bits.symm 0) fun T k _ =>
      PublicRun.observeBook sid E Y ρ B s r.choice r.matrix fake T k

def seededHonestView (G : D' → Base S Sid) (Y : E.CallerProgram W Bool) (ρ : Device W Ref)
    (fake : Bool) : Switch.View S :=
  Switch.mix (𝒰 D') fun c => honestAt E sid enc key Y ρ fake (G c)

theorem honest_seeded_all (Y : E.CallerProgram W Bool) (ρ : Device W Ref)
    (ok : E.allowed sid ∅ Y) {Q : ℕ}
    (hq : OracleComp.IsCostBounded (E.count W) Y Q)
    (hH : FoolsLocal (2 * (Q + honestReads S)) H) (hG : FoolsLocal (2 * Q) G)
    (fake : Bool) (A : Finset S.A) (a : S.A) (C : Switch.Challenge S) :
    seededTest H key (seededHonestView E sid enc key G Y ρ fake) A a C =
      Switch.test key (E.honestView sid enc key Y ρ fake) A a C := sorry
end QromOT.BatchOT.Grouped.Lattice.Certified.Seeded
