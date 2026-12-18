import QromOT.Grouped.Certified.Instance.SetupAux.Entry
import QromOT.Efficiency.Simulator.WordStage

/-! # X1a: fetchers and compiled grouped codes

A grouped read program `p : (shape k).Code β` issues typed table reads `Reads.get x`. A
`Fetcher` implements those reads twice over a common operation set `Op`:

* `typed a x`: a typed program returning the value of the address `x` (for the honest fetcher
  the lowered coherent read, for the reduction fetcher `pure (T x)` of a table carried in `a`);
* `run (a, w)`: one uniform word program, fed *arbitrary* words `w`, which agrees with
  `typed` on the canonical address words `fetchWord (κ a) x` (`exact`).

`Fetcher.interp a p` substitutes `typed a` for the reads of `p`. A `Compiled F code p` is a
binary-style `WordStage` (`Simulator/WordStage.lean`) for the family `fun a => F.interp a (p a)`:
a uniform word program whose output is exact (the `code` word of the typed result) on every
index. Exactness is never required on noncanonical words: sequencing (`Compiled.bind`) feeds
the continuation the canonical word of the first result.

Word layout (`fetchWord_eq`): the address word in the format session of the setup entry code,
`tagWord (purposeIndex d) ++ word (inputCode k d) x ++ zeros`. It is exactly the address part of
a programmed setup entry (`setupEntry_eq`), and the answer part of an entry is the value word
followed by zeros (`valueWord_eq_answerPart`).

Interface: `fetchWord`, `valueWord`, `Fetcher`, `Fetcher.comap`, `Fetcher.interp`, `Compiled`,
`Compiled.fetch`, `Compiled.bind` (FOUR-WAY-PLAN2.md Appendix C, statements unchanged), and
`Compiled.map`, `Compiled.pure`, `Compiled.ite`, `Compiled.ofEq`, `interp_bind`, `interp_pure`,
`interp_get`, `interp_map`, `interp_fetch`.
-/
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1600000
set_option synthInstance.maxSize 4096

namespace QromOT.BatchOT.Grouped.Lattice.Certified
open Cslib Cslib.Quantum Cslib.Crypto Cslib.Probability
open Cslib.Crypto.Protocols.UC Cslib.Crypto.Protocols.UC.Quantum
open Turing.MultiTapeTM
open QromOT.BatchOTq QromOT.BatchOT.Grouped.Shape QromOT.BatchOT.Grouped.Shape.Encoding
open QromOT.BatchOT.Global.SimQPT (WordStage)
open QromOT.BatchOT.Global.CertifiedNetworkPorts (word)
open QromOT.BatchOT.Global.CertifiedPartyUniform (tagWord encSizedWord)
open FS.Growing FourWay

/-- The address word a fetch program receives: purpose tag, input code, zero padding
(`setupEntry` without the answer part). -/
def fetchWord (k : ℕ) (x : (shape k).Address) : List Bool :=
  List.ofFn ((@encoding Unit formatSession k).address.enc ((), x))

/-- The answer word a fetch program returns: the purpose's answer code, unpadded. -/
def valueWord (k : ℕ) (x : (shape k).Address) (v : (shape k).Value x) : List Bool :=
  word (answerCode k x.1) v

/-! ### Word layout -/

/-- The fetch word is the address word of the format session. -/
theorem fetchWord_word (k : ℕ) (x : (shape k).Address) :
    fetchWord k x = word (@encoding Unit formatSession k).address ((), x) := rfl

/-- **Layout of the fetch word**: no session bits, the purpose tag, the input code, zeros. -/
theorem fetchWord_eq (k : ℕ) (d : Purpose) (x : (shape k).Input d) :
    fetchWord k ⟨d, x⟩ = tagWord (purposeIndex d) ++ word (inputCode k d) x ++
      List.replicate (inputMax k - (inputCode k d).width) false := by
  rw [fetchWord_word, @encoding_address_word Unit formatSession k () d x]
  rfl

/-- The fetch word is computed from the input's code word by `addressOf` at the format session. -/
theorem addressOf_fetchWord (k : ℕ) (d : Purpose) (x : (shape k).Input d) :
    @addressOf Unit formatSession () d (k, word (inputCode k d) x) = fetchWord k ⟨d, x⟩ :=
  @addressOf_word Unit formatSession () d k x

/-- `addressOf` at the format session is polynomial time. -/
theorem fetchAddress_ppt (d : Purpose) :
    ComputableInPolyTime (@addressOf Unit formatSession () d) encSizedWord encBits :=
  @addressOf_ppt Unit formatSession () d

theorem fetchWord_length (k : ℕ) (x : (shape k).Address) :
    (fetchWord k x).length = (@encoding Unit formatSession k).address.width :=
  List.length_ofFn

/-- **The fetch word is the address part of the programmed setup entry.** -/
theorem setupEntry_eq (k : ℕ) (x : (shape k).Address) (v : (shape k).Value x) :
    setupEntry k ⟨x, v⟩ =
      fetchWord k x ++ List.ofFn ((@encoding Unit formatSession k).answer x v) := rfl

/-- The value word is the answer-code prefix of the padded answer word. -/
theorem valueWord_eq_answerPart (k : ℕ) (d : Purpose) (x : (shape k).Input d)
    (v : (shape k).Answer d) :
    valueWord k ⟨d, x⟩ v =
      answerPart d (k, List.ofFn ((@encoding Unit formatSession k).answer ⟨d, x⟩ v)) :=
  (@encoding_answerPart Unit formatSession k d x v).symm

/-- The padded answer word is the value word followed by zeros. -/
theorem answer_valueWord (k : ℕ) (d : Purpose) (x : (shape k).Input d)
    (v : (shape k).Answer d) :
    List.ofFn ((@encoding Unit formatSession k).answer ⟨d, x⟩ v) =
      valueWord k ⟨d, x⟩ v ++ List.replicate (answerSize k - (answerCode k d).width) false :=
  @encoding_answer_word Unit formatSession k d x v

/-! ### Fetchers -/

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
  ppt := F.ppt.preprocess ((hf.comp (ComputableInPolyTime.fst j encBits)).prod
    (ComputableInPolyTime.snd j encBits))
  exact b x := F.exact (f b) x

/-- The operation names of a fetcher are finite (part of its certificate). -/
theorem Fetcher.finite (F : Fetcher Op i κ) : Finite Op := F.ppt.finite_operations

/-- The typed interpretation of a grouped code under a fetcher. -/
def Fetcher.interp (a : α) {β : Type} (p : (shape (κ a)).Code β) : FunctionOracleComp Op β :=
  ProbOracleComp.simulate (F.typed a) p

section Interp
variable (a : α) {β γ : Type}

theorem interp_pure (v : β) : F.interp a (pure v : (shape (κ a)).Code β) = pure v := rfl

theorem interp_bind (p : (shape (κ a)).Code β) (q : β → (shape (κ a)).Code γ) :
    F.interp a (p >>= q) = F.interp a p >>= fun y => F.interp a (q y) :=
  ProbOracleComp.simulate_bind _ _ _

theorem interp_map (g : β → γ) (p : (shape (κ a)).Code β) :
    F.interp a (g <$> p) = g <$> F.interp a p :=
  ProbOracleComp.simulate_map _ _ _

theorem interp_get (x : (shape (κ a)).Address) : F.interp a (Reads.get x) = F.typed a x :=
  ProbOracleComp.simulate_query _ _

theorem interp_fetch (d : Purpose) (x : (shape (κ a)).Input d) :
    F.interp a (Reads.fetch (shape (κ a)) d x) = F.typed a ⟨d, x⟩ :=
  interp_get F a ⟨d, x⟩

theorem comap_interp {β' : Type} (j : β' ↪ List Bool) (f : β' → α)
    (hf : ComputableInPolyTime f j i) (b : β') (p : (shape (κ (f b))).Code γ) :
    (F.comap j f hf).interp b p = F.interp (f b) p := rfl

end Interp

/-! ### Compiled codes -/

/-- A compiled family of grouped codes. -/
abbrev Compiled {Y : α → Type} (code : (a : α) → BitCode (Y a))
    (p : (a : α) → (shape (κ a)).Code (Y a)) :=
  WordStage (Op := Op) i code (fun a => F.interp a (p a))

/-- Transport a compiled code along a pointwise equality of grouped codes. -/
def Compiled.ofEq {Y : α → Type} {code : (a : α) → BitCode (Y a)}
    {p q : (a : α) → (shape (κ a)).Code (Y a)} (hp : Compiled F code p) (h : ∀ a, p a = q a) :
    Compiled F code q :=
  WordStage.ofEq hp fun a => congrArg (F.interp a) (h a)


/-- A returned value with a polynomial-time code word, compiled. -/
def Compiled.pure {Y : α → Type} {code : (a : α) → BitCode (Y a)} (x : (a : α) → Y a)
    (hx : ComputableInPolyTime (fun a => word (code a) (x a)) i encBits) :
    Compiled F code (fun a => (Pure.pure (x a) : (shape (κ a)).Code (Y a))) :=
  haveI := F.finite
  WordStage.pureWord x hx

/-- One fetch, compiled. -/
def Compiled.fetch (hκ : ComputableInPolyTime κ i encUnary) (d : Purpose)
    (x : (a : α) → (shape (κ a)).Input d)
    (hx : ComputableInPolyTime (fun a => word (inputCode (κ a) d) (x a)) i encBits) :
    Compiled F (fun a => answerCode (κ a) d) (fun a => Reads.fetch (shape (κ a)) d (x a)) where
  run a := F.run (a, @addressOf Unit formatSession () d (κ a, word (inputCode (κ a) d) (x a)))
  ppt := F.ppt.preprocess (ComputableInPolyTime.id'.prod ((fetchAddress_ppt d).comp (hκ.prod hx)))
  exact a := by
    rw [addressOf_fetchWord, F.exact, interp_fetch]
    rfl


/-- Sequencing: the continuation is compiled over the index extended by the first result. -/
def Compiled.bind {Y Z : α → Type} {cy : (a : α) → BitCode (Y a)} {cz : (a : α) → BitCode (Z a)}
    {p : (a : α) → (shape (κ a)).Code (Y a)} (hp : Compiled F cy p)
    (q : (a : α) → Y a → (shape (κ a)).Code (Z a))
    (raw : α × List Bool → FunctionOracleComp Op (List Bool))
    (hraw : IsOraclePPTOn (encProd i encBits) encBits raw)
    (hex : ∀ a y, raw (a, word (cy a) y) = word (cz a) <$> F.interp a (q a y)) :
    Compiled F cz (fun a => p a >>= q a) :=
  WordStage.ofEq (WordStage.bind hp (fun a y => F.interp a (q a y)) raw hraw hex)
    fun a => (interp_bind F a (p a) (q a)).symm

/-- Deterministic postprocessing, implemented on every word and exact on canonical ones. -/
def Compiled.map {Y Z : α → Type} {cy : (a : α) → BitCode (Y a)} {cz : (a : α) → BitCode (Z a)}
    {p : (a : α) → (shape (κ a)).Code (Y a)} (hp : Compiled F cy p) (g : (a : α) → Y a → Z a)
    (raw : α × List Bool → List Bool)
    (hraw : ComputableInPolyTime raw (encProd i encBits) encBits)
    (hex : ∀ a y, raw (a, word (cy a) y) = word (cz a) (g a y)) :
    Compiled F cz (fun a => g a <$> p a) :=
  WordStage.ofEq (WordStage.map hp g raw hraw hex) fun a => (interp_map F a (g a) (p a)).symm

/-- A polynomial-time decidable branch on the index; only the selected stage runs. -/
def Compiled.ite {Y : α → Type} {code : (a : α) → BitCode (Y a)} (c : α → Prop)
    [∀ a, Decidable (c a)] (hc : ComputableInPolyTime (fun a => decide (c a)) i encBool)
    {p q : (a : α) → (shape (κ a)).Code (Y a)} (hp : Compiled F code p) (hq : Compiled F code q) :
    Compiled F code (fun a => if c a then p a else q a) where
  run a := if c a then hp.run a else hq.run a
  ppt := IsOraclePPTOn.ite hc hp.ppt hq.ppt
  exact a := by
    by_cases h : c a
    · simp only [h, ↓reduceIte]; exact hp.exact a
    · simp only [h, ↓reduceIte]; exact hq.exact a

end QromOT.BatchOT.Grouped.Lattice.Certified
