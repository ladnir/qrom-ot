import QromOT.Efficiency.Honest.Read
import QromOT.Global.Authenticated.Forward

/-! # Concrete word law for the simulator's adversary-origin basis reads -/

noncomputable section
set_option backward.isDefEq.respectTransparency false
namespace QromOT.BatchOT.Global.SimQPT

open Cslib Cslib.Quantum Cslib.Probability Cslib.Crypto.Protocols.UC Cslib.Crypto.Protocols.UC.Quantum
open QromOT.BatchOTq SessionRouting GlobalLayout BasisGates CertifiedSimLower HonestQPTRead
open Cslib.Crypto.Protocols.UC.GlobalPort (Stamped)
open Cslib.Crypto.Protocols.UC.ProgrammableRO (Position)
open Turing.MultiTapeTM ComputableInPolyTime

variable {P : Params} {Sid : Type} [Session Sid]

abbrev SimImport (P : Params) (Sid : Type) :=
  AuthenticatedForward.NetworkSpec P ⊕ₒ Stamped (Position Sid 2) (AuthenticatedForward.LocalR P)

abbrev SimLending (P : Params) (Sid : Type) [Session Sid] :=
  Sum.elim (AuthenticatedForward.NetworkL P) (Stamped (Position Sid 2) (AuthenticatedForward.LocalL P Sid))

abbrev SimQuery (P : Params) (Sid : Type) :=
  RoutedNetQ 2 (BatchInput P) (AuthenticatedForward.Back P) ⊕
    (GlobalPort.Caller (Position Sid 2) × Quantum.ProgrammableRO.Request (AuthenticatedLayout.Value (P := P)))

abbrev simulatorEval (P : Params) (Sid : Type) : SimQuery P Sid :=
  .inr (.adversary,.eval)

def stampedRead (sid : Sid) (h : HashPort) (x : Word (h.inputBits P)) :
    ProbOracleComp (QPorts (ReceiverRuntime.W P Sid) (SimLending P Sid) (SimImport P Sid))
      (Word (h.outputBits P)) :=
  ReceiverBasisRead.nativeWord (Sid := Sid) h <$>
    ReceiverBasisRead.readWord Function.Embedding.inl (GlobalLayout.encode sid h x)
      (fun op => ProbOracleComp.query
        (spec := QPorts (ReceiverRuntime.W P Sid) (SimLending P Sid) (SimImport P Sid)) (.inl op))
      (ProbOracleComp.query
        (spec := QPorts (ReceiverRuntime.W P Sid) (SimLending P Sid) (SimImport P Sid))
        (.inr ⟨simulatorEval P Sid,Function.Embedding.inl⟩))

theorem receiver_stamp_read (sid : Sid) (C : Finset (Fin 2))
    (h : HashPort) (x : Word (h.inputBits P)) :
    ProbOracleComp.simulate (Quantum.GlobalPort.stamp (AuthenticatedForward.Access sid C))
      (ProbOracleComp.simulate (AuthenticatedForward.redirect sid C) (ReceiverRuntime.readNative sid h x)) =
      stampedRead sid h x := by
  simp only [ReceiverRuntime.readNative, ReceiverBasisRead.readPublic, ReceiverBasisRead.readWord,
    stampedRead, ProbOracleComp.simulate_map, ProbOracleComp.simulate_bind, ProbOracleComp.simulate_query,
    ProbOracleComp.simulate_pure, AuthenticatedForward.redirect, Quantum.GlobalPort.stamp, Quantum.GlobalPort.onRight,
    Cslib.Crypto.Protocols.UC.GlobalPort.install]


private def toWord (n : ℕ) (w : List Bool) : Word n := fun i => w[i.val]?.getD false

private theorem toWord_ofFn {n : ℕ} (w : Word n) : toWord n (List.ofFn w) = w := by
  funext i
  simp [toWord, i.isLt]

theorem simulator_word_read (sid : Sid) (h : HashPort) (x : Word (h.inputBits P))
    (w : WordInterface (SimImport P Sid)) {card : SimQuery P Sid → ℕ}
    (lend : ∀ j, SimLending P Sid j ≃ Fin (card j))
    (p : WirePos (ReceiverRuntime.W P Sid)) (limit : ℕ) :
    let e : ReceiverRuntime.Reg P Sid ↪ ReceiverRuntime.W P Sid := Function.Embedding.inl
    let q := simulatorEval P Sid
    List.ofFn <$> qLowerWith w lend p limit (ProbOracleComp.simulate (replace load) (stampedRead sid h x)) =
    (fun z => List.ofFn (ReceiverBasisRead.nativeWord (Sid := Sid) h (toWord (answerBits P) z))) <$>
      readPort (w.channel q) (encProd encBits (encList encUnary) (w.request q, lentPositions p (lend q) e))
        (List.ofFn fun j => p (e j)) (addressBits P Sid)
        (List.ofFn (Fin.append (GlobalLayout.encode sid h x) (0 : Word (answerBits P)))) := by
  dsimp only
  unfold stampedRead
  rw [ProbOracleComp.simulate_map, qLowerWith_map, Functor.map_map]
  let e : ReceiverRuntime.Reg P Sid ↪ ReceiverRuntime.W P Sid := Function.Embedding.inl
  let q := simulatorEval P Sid
  have hUnit : (fun _ => ()) <$> ProbOracleComp.query
      (spec := QPorts (ReceiverRuntime.W P Sid) (SimLending P Sid) (SimImport P Sid)) (.inr ⟨q,e⟩) =
        ProbOracleComp.query
          (spec := QPorts (ReceiverRuntime.W P Sid) (SimLending P Sid) (SimImport P Sid)) (.inr ⟨q,e⟩) := by
    change (fun _ : Unit => ()) <$> _ = _
    have h : (fun _ : Unit => ()) = id := by funext u; cases u; rfl
    rw [h, id_map]
  rw [← lowered_stamped_read w lend p limit q e e (GlobalLayout.encode sid h x), hUnit, Functor.map_map]
  congr 1
  funext z
  simp [toWord_ofFn]

/-- The native answer occupies a prefix of the common public answer word.
Zero extension gives the same total behavior on arbitrary syntactic replies. -/
theorem nativeWord_prefix (h : HashPort) (z : List Bool) :
    List.ofFn (ReceiverBasisRead.nativeWord (Sid := Sid) h (toWord (answerBits P) z)) =
      (z ++ List.replicate (h.outputBits P) false).take (h.outputBits P) := by
  apply List.ext_getElem
  · simp
  intro j h₁ h₂
  have hj : j < h.outputBits P := by simpa using h₁
  simp only [ReceiverBasisRead.nativeWord, xorInput, BitString.fstBits, GlobalLayout.layout,
    List.getElem_ofFn, List.getElem_take]
  by_cases hz : j < z.length
  · simp [toWord, List.getElem?_eq_getElem hz, List.getElem_append_left hz]
  · have hge : z.length ≤ j := Nat.le_of_not_gt hz
    simp [toWord, List.getElem?_eq_none hge, List.getElem_append_right hge]

def answerPrefix (width : ℕ) (z : List Bool) : List Bool :=
  (z ++ List.replicate width false).take width

theorem answerPrefix_ppt {α : Type} {i : α ↪ List Bool} {width : α → ℕ}
    (h : ComputableInPolyTime width i encUnary) :
    ComputableInPolyTime (fun x : α × List Bool => answerPrefix (width x.1) x.2)
      (encProd i encBits) encBits := by
  have hw := h.comp (fst i encBits)
  exact bitsTakeWithInput (bitsAppend (snd i encBits) ((bitsReplicate false).comp hw)) hw

theorem simulator_read_ppt {Ch α : Type} [DecidableEq Ch] [Finite Ch] {i : α ↪ List Bool}
    (channel : Ch) {request init : α → List Bool} {positions : α → List ℕ}
    {addressWidth answerWidth : α → ℕ}
    (hr : ComputableInPolyTime request i encBits)
    (hp : ComputableInPolyTime positions i (encList encUnary))
    (ha : ComputableInPolyTime addressWidth i encUnary)
    (hx : ComputableInPolyTime init i encBits)
    (hb : ComputableInPolyTime answerWidth i encUnary) :
    IsOraclePPTOn i encBits (fun a =>
      answerPrefix (answerWidth a) <$> readPort channel (request a) (positions a) (addressWidth a) (init a)) :=
  (readPort_ppt channel hr hp ha hx).map_with (answerPrefix_ppt hb)

end QromOT.BatchOT.Global.SimQPT
