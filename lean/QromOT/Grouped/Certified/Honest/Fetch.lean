import QromOT.Grouped.Certified.Honest.FetchAux.Read
import QromOT.Grouped.Certified.Honest.FetchAux.Width
import QromOT.Grouped.Certified.Compile.Gather

/-! # X2r: the honest coherent fetcher

`honestFetch sid : HonestFetcher Sid` implements the honest party's coherent reads
`honestTyped sid` (X2t) on words, mirroring the binary `HonestQPTReadWord.packedRead`:

* `honestRun sid ((p, i), w)`: load the register word `honestInit sid k w` (session word, the
  address word `w`, zero answer wires), run one public read `honestPort sid i k` (load, stamped
  evaluation at origin `⟨sid, some i⟩`, measure, unload; the binary `readPort`), and keep the
  first `fetchWidth (k, w)` answer bits, the width of the answer code of the purpose tagged in
  `w` (`SimQPT.answerPrefix`). Here `k = p.secParam`.
* `honestRun_ppt`: polynomial time on every word (`SimQPT.simulator_read_ppt`).
* `honestRun_exact`: on the fetch word of `x` it is `valueWord k x <$> honestTyped sid (p, i) x`.
  The typed read decodes the measured answer with D0b's explicit decoder
  `(encoding k).decode x`, whose code word is the prefix of the answer word
  (`encoding_decode_word`); `honestTyped_map` rewrites the typed read to `honestPort`.

`honestFetch_typed` is `rfl`; the orders are D0's `Fetcher.orders` (`honestFetch_orders`).
-/
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1600000
set_option synthInstance.maxSize 4096
namespace QromOT.BatchOT.Grouped.Lattice.FourWay
open Cslib Cslib.Quantum Cslib.Crypto Cslib.Probability Cslib.Crypto.Protocols.UC
open Cslib.Crypto.Protocols.UC.Quantum Cslib.Crypto.Protocols.UC.Quantum.Computational
open QromOT.BatchOTq QromOT.BatchOT.Grouped.Shape QromOT.BatchOT.Grouped.Shape.Encoding
open FS.Growing FS.Growing.Regev Certified
open Turing.MultiTapeTM DepWordInterface
open Global.CertifiedNetworkPorts (word)
open Global.SimQPT (answerPrefix)

variable {Sid : Type} [Global.Session Sid] [DecidableEq Sid] (sid : Sid)

/-- The register word of a read of the address word `w`: session word, `w`, zero answer wires. -/
def honestInit (k : ℕ) (w : List Bool) : List Bool :=
  word Global.Session.wire sid ++ w ++ List.replicate (encoding (Sid := Sid) k).width false

/-- **The honest fetch program on words**: one public read of the register word, cut to the
answer width of the tagged purpose. -/
def honestRun (p : (PPTParam 2 × Fin 2) × List Bool) :
    FunctionOracleComp (DeviceOperation ⊕ (setupPort (Sid := Sid)).words.Channel) (List Bool) :=
  answerPrefix (fetchWidth (p.1.1.secParam, p.2)) <$>
    honestPort sid p.1.2 p.1.1.secParam (honestInit sid p.1.1.secParam p.2)

/-! ### Exactness on fetch words (fixed `k`) -/

omit [DecidableEq Sid] in
/-- The canonical register word is the register word of the fetch word. -/
theorem honestInit_fetch (k : ℕ) (d : Purpose) (y : (shape k).Input d) :
    honestInit sid k (fetchWord k ⟨d, y⟩) =
      List.ofFn (Fin.append ((encoding (Sid := Sid) k).address.enc (sid, ⟨d, y⟩))
        (0 : Fin (encoding (Sid := Sid) k).width → Bool)) := by
  have h0 : List.ofFn (0 : Fin (encoding (Sid := Sid) k).width → Bool) =
      List.replicate (encoding (Sid := Sid) k).width false := List.ofFn_const _ false
  rw [List.ofFn_fin_append, h0]
  change _ = word (encoding (Sid := Sid) k).address (sid, ⟨d, y⟩) ++ _
  rw [encoding_address_word, honestInit, fetchWord_eq]
  simp only [List.append_assoc]

omit [DecidableEq Sid] in
/-- The code word of the decoded answer is the answer prefix of the answer word. -/
theorem valueWord_decode (k : ℕ) (d : Purpose) (y : (shape k).Input d)
    (z : Fin (encoding (Sid := Sid) k).width → Bool) :
    valueWord k ⟨d, y⟩ ((encoding (Sid := Sid) k).decode ⟨d, y⟩ z) =
      answerPrefix (answerCode k d).width (List.ofFn z) := by
  change word (answerCode k d) _ = _
  rw [encoding_decode_word, answerPart, answerPrefix, List.take_append_of_le_length]
  rw [List.length_ofFn]
  exact answer_fit k d

/-- **Exactness**: on the fetch word of `x`, the word program is the typed read, encoded. -/
theorem honestRun_exact (a : PPTParam 2 × Fin 2) (x : (shape a.1.secParam).Address) :
    honestRun sid (a, fetchWord a.1.secParam x) =
      valueWord a.1.secParam x <$> honestTyped sid a x := by
  obtain ⟨d, y⟩ := x
  rw [honestTyped_map sid a ⟨d, y⟩ _ _ (valueWord_decode a.1.secParam d y), ← honestInit_fetch,
    honestRun]
  dsimp only
  rw [fetchWidth_fetch]

/-! ### Polynomial time on every word -/

/-- The index and word encoding of the honest fetch program. -/
abbrev runEnc : (PPTParam 2 × Fin 2) × List Bool ↪ List Bool :=
  encProd (encProd (encPPTParam 2) (encFinite (Fin 2))) encBits

/-- **The honest fetch program is polynomial time** on every index and word. -/
theorem honestRun_ppt : IsOraclePPTOn runEnc encBits (honestRun sid) := by
  have hsec : ComputableInPolyTime (fun p : PPTParam 2 => p.secParam) (encPPTParam 2) encUnary := by
    fun_prop
  have h1 := ComputableInPolyTime.fst
    (encProd (encPPTParam 2) (encFinite (Fin 2))) encBits
  have hw := ComputableInPolyTime.snd
    (encProd (encPPTParam 2) (encFinite (Fin 2))) encBits
  have hk := ComputableInPolyTime.comp' (g := fun p : (PPTParam 2 × Fin 2) × List Bool => p.1.1)
    hsec ((ComputableInPolyTime.fst (encPPTParam 2) (encFinite (Fin 2))).comp h1)
  have hi := (ComputableInPolyTime.snd (encPPTParam 2) (encFinite (Fin 2))).comp h1
  have hg := ComputableInPolyTime.range.comp ((encoding_gate_ppt (Sid := Sid)).comp hk)
  have hreq := (((ComputableInPolyTime.of_finite (encOut := encBits)
    (fun i : Fin 2 => Global.HonestQPTReadWord.evalRequest sid i)).comp hi).prod hg).encoding_comp
  have ha := (encoding_addressWidth_ppt (Sid := Sid)).comp hk
  have hinit := ComputableInPolyTime.bitsAppend
    (ComputableInPolyTime.bitsAppend (ComputableInPolyTime.const (word Global.Session.wire sid)) hw)
    ((ComputableInPolyTime.bitsReplicate false).comp ((encoding_width_ppt (Sid := Sid)).comp hk))
  have hb := fetchWidth_ppt.comp (hk.prod hw)
  exact Global.SimQPT.simulator_read_ppt (false : (setupPort (Sid := Sid)).words.Channel)
    hreq hg ha hinit hb

/-! ### The fetcher -/

/-- **X2r: the honest coherent fetcher.** -/
def honestFetch : HonestFetcher Sid where
  typed := honestTyped sid
  run := honestRun sid
  ppt := honestRun_ppt sid
  exact := honestRun_exact sid

theorem honestFetch_typed : (honestFetch sid).typed = honestTyped sid := rfl

theorem honestFetch_run : (honestFetch sid).run = honestRun sid := rfl

/-- The gather orders of the honest fetcher (D0: every fetcher has them). -/
theorem honestFetch_orders : (honestFetch sid).Orders := Fetcher.orders _

end QromOT.BatchOT.Grouped.Lattice.FourWay
