import QromOT.Efficiency.Honest.Read
import QromOT.Efficiency.Setup.Deployment
import QromOT.Global.Receiver.Real

/-! # The executable-shaped word law for a stamped real hash read -/

noncomputable section
set_option backward.isDefEq.respectTransparency false
namespace QromOT.BatchOT.Global.HonestQPTAtomic

open Cslib Cslib.Quantum Cslib.Probability Cslib.Crypto.Protocols.UC Cslib.Crypto.Protocols.UC.Quantum
open Turing.MultiTapeTM
open QromOT.BatchOTq SessionRouting AuthenticatedLayout BasisGates CertifiedSimLower HonestQPTRead
open Cslib.Crypto.Protocols.UC.GlobalPort (Stamped Caller)
open Cslib.Crypto.Protocols.UC.ProgrammableRO (Position)

variable {P : Params} {Sid Lend : Type} [Session Sid]

private abbrev WiresAt (P : Params) (Sid Lend : Type) [Session Sid] := ReceiverReal.Reg P Sid ⊕ Lend
private abbrev Import (P : Params) (Sid : Type) := Stamped (Position Sid 2) (SetupR P)
private abbrev Lending (P : Params) (Sid : Type) [Session Sid] := Stamped (Position Sid 2) (SetupL P Sid 0)

abbrev evalQuery (sid : Sid) (i : Fin 2) : CertifiedSetupWords.Query P Sid :=
  (.component ⟨sid, some i⟩, .eval)

/-- One real physical read with the party's authenticated origin installed.
The target owns the first summand of its activation's wires. -/
def read (sid : Sid) (i : Fin 2) (g : HashPort) (x : Word (g.inputBits P)) :
    ProbOracleComp (QPorts (WiresAt P Sid Lend) (Lending P Sid) (Import P Sid)) (Word (g.outputBits P)) :=
  ReceiverBasisRead.nativeWord (Sid := Sid) g <$>
    ReceiverBasisRead.readWord Function.Embedding.inl (GlobalLayout.encode sid g x)
      (fun op => ProbOracleComp.query (spec := QPorts (WiresAt P Sid Lend) (Lending P Sid) (Import P Sid)) (.inl op))
      (ProbOracleComp.query (spec := QPorts (WiresAt P Sid Lend) (Lending P Sid) (Import P Sid))
        (.inr ⟨evalQuery sid i,Function.Embedding.inl⟩))

private def toWord (n : ℕ) (w : List Bool) : Word n := fun i => w[i.val]?.getD false

private theorem toWord_ofFn {n : ℕ} (w : Word n) : toWord n (List.ofFn w) = w := by
  funext i
  simp [toWord, i.isLt]

/-- The real atomic read lowers to the concrete bit program, with the
encoded installed origin and ordered lent wires. -/
theorem word_read (sid : Sid) (i : Fin 2) (g : HashPort) (x : Word (g.inputBits P))
    (p : WirePos (WiresAt P Sid Lend)) (limit : ℕ) :
    let w := (CertifiedSetupWords.words (fun _ => P) sid).atParam 0
    let lend := CertifiedSetupWords.lend (P := P) (Sid := Sid) 0
    let e : ReceiverReal.Reg P Sid ↪ WiresAt P Sid Lend := Function.Embedding.inl
    let q : CertifiedSetupWords.Query P Sid := evalQuery sid i
    List.ofFn <$> qLowerWith w lend p limit (ProbOracleComp.simulate (replace load)
      (read (Lend := Lend) sid i g x)) =
    (fun z => List.ofFn (ReceiverBasisRead.nativeWord (Sid := Sid) g (toWord (GlobalLayout.answerBits P) z))) <$>
      readPort (w.channel q) (encProd encBits (encList encUnary) (w.request q, lentPositions p (lend q) e))
        (List.ofFn fun j => p (e j)) (GlobalLayout.addressBits P Sid)
        (List.ofFn (Fin.append (GlobalLayout.encode sid g x) (0 : Word (GlobalLayout.answerBits P)))) := by
  dsimp only
  unfold read
  rw [ProbOracleComp.simulate_map, qLowerWith_map, Functor.map_map]
  let w := (CertifiedSetupWords.words (fun _ => P) sid).atParam 0
  let lend := CertifiedSetupWords.lend (P := P) (Sid := Sid) 0
  let e : ReceiverReal.Reg P Sid ↪ WiresAt P Sid Lend := Function.Embedding.inl
  let q : CertifiedSetupWords.Query P Sid := evalQuery sid i
  have hUnit : (fun _ => ()) <$> ProbOracleComp.query
      (spec := QPorts (WiresAt P Sid Lend) (Lending P Sid) (Import P Sid)) (.inr ⟨q,e⟩) =
        ProbOracleComp.query (spec := QPorts (WiresAt P Sid Lend) (Lending P Sid) (Import P Sid))
          (.inr ⟨q,e⟩) := by
    change (fun _ : Unit => ()) <$> _ = _
    have h : (fun _ : Unit => ()) = id := by funext u; cases u; rfl
    rw [h, id_map]
  rw [← lowered_stamped_read w lend p limit q e e (GlobalLayout.encode sid g x), hUnit, Functor.map_map]
  congr 1
  funext x
  simp [toWord_ofFn]

end QromOT.BatchOT.Global.HonestQPTAtomic
