import QromOT.Grouped.Certified.Controller.TypedAux.Call
import QromOT.Efficiency.Honest.Read

/-! # X3r: the lowered coherent read of the controller as one `readPort` call

`simTyped sid p x` (X3t) lowers `Encoding.publicRead` after the constant-XOR replacement and the
access stamp. Stamping commutes with the replacement on the read (`stamp_load`), so the stamped
program is the binary `readWord` circuit `stampedRead` (load, adversary-origin evaluation,
measure, clear), decoded by the D0b decoder (`stamp_publicRead`, `simTyped_eq`). Its lowering is
`readPort` on the setup evaluation channel `.inr false`, with request `evalWord`, scratch and lent
positions `0 … gate - 1` and initial word `address ++ 0^width` (`lower_stampedRead`, from the
binary `lowered_stamped_read`). The address word is the session word followed by the fetch word
(`address_fetchWord`).
-/
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1600000
set_option synthInstance.maxSize 4096
namespace QromOT.BatchOT.Grouped.Lattice.FourWay.SimFetch
open Cslib Cslib.Quantum Cslib.Crypto Cslib.Probability Cslib.Crypto.Protocols.UC
open Cslib.Crypto.Protocols.UC.Quantum Cslib.Crypto.Protocols.UC.Quantum.Computational
open QromOT.BatchOTq QromOT.BatchOT.Grouped.Shape QromOT.BatchOT.Grouped.Shape.Encoding
open FS.Growing FS.Growing.Regev Certified
open Turing.MultiTapeTM DepWordInterface
open QromOT.BatchOT.Global.BasisGates (load replace_xor readPort)
open QromOT.BatchOT.Global.CertifiedSimLower (replace)
open QromOT.BatchOT.Global.CertifiedNetworkPorts (word)

/-- The access stamp leaves an elementary register load unchanged. -/
theorem stamp_load {I Q J V : Type} {B L : Q → Type} {R K : J → Type}
    (P : Set (GlobalPort.Caller I)) {n : ℕ} (e : Fin n ↪ V) (v : Fin n → Bool) :
    ProbOracleComp.simulate (Quantum.GlobalPort.stamp (R := R) (B := B) (K := K) (L := L) P)
      (QromOT.BatchOT.Global.BasisGates.load e v) = QromOT.BatchOT.Global.BasisGates.load e v := by
  unfold QromOT.BatchOT.Global.BasisGates.load
  generalize (List.finRange n).filter v = l
  induction l with
  | nil => rfl
  | cons i l ih =>
    simp only [QromOT.BatchOT.Global.BasisGates.emit, ProbOracleComp.simulate_bind,
      ProbOracleComp.simulate_query, ih]
    rfl

variable {Sid : Type} [Global.Session Sid] [DecidableEq Sid] (sid : Sid)

/-- The stamped import spec of a simulated branch. -/
abbrev StampT (k : ℕ) :=
  QPorts (encoding (Sid := Sid) k).SimWire
    (Sum.elim (Sum.elim (LP (batch k)) (Sim.BackL (shape k) 0))
      (GlobalPort.Stamped (ProgrammableRO.Position Sid 2) ((encoding (Sid := Sid) k).setupL 0)))
    (netSpec (Sim.Net (shape k)) (Sim.Answer (batch k)) ⊕ₒ
      GlobalPort.Stamped (ProgrammableRO.Position Sid 2) (Encoding.setupR (shape k)))

/-- The adversary-origin evaluation, stamped. -/
def evalCall (k : ℕ) : ProbOracleComp (StampT (Sid := Sid) k) Unit :=
  (fun _ => ()) <$> ProbOracleComp.query (spec := StampT (Sid := Sid) k)
    (.inr ⟨.inr (GlobalPort.Caller.adversary, .eval), Function.Embedding.inl⟩)

/-- The stamped public read, as a `readWord` circuit. -/
def stampedRead (k : ℕ) (x : (shape k).Address) :
    ProbOracleComp (StampT (Sid := Sid) k) (Fin (encoding (Sid := Sid) k).width → Bool) :=
  QromOT.BatchOT.Global.ReceiverBasisRead.readWord (b := (encoding (Sid := Sid) k).width)
    Function.Embedding.inl ((encoding (Sid := Sid) k).address.enc (sid, x))
    (fun op => ProbOracleComp.query (spec := StampT (Sid := Sid) k) (.inl op))
    (evalCall (Sid := Sid) k)

omit [DecidableEq Sid] in
/-- **Stamp and replacement of the public read**: the stamped `readWord` circuit, decoded. -/
theorem stamp_publicRead (k : ℕ) (C : Finset (Fin 2)) (x : (shape k).Address) :
    ProbOracleComp.simulate
      (Quantum.GlobalPort.stamp
        (Cslib.Crypto.Protocols.UC.GlobalPort.access (ProgrammableRO.held sid 2)
          ProgrammableRO.Position.party C))
      (ProbOracleComp.simulate
        (QromOT.BatchOT.Global.CertifiedSimLower.replace QromOT.BatchOT.Global.BasisGates.load)
        ((encoding (Sid := Sid) k).publicRead sid C x)) =
    (encoding (Sid := Sid) k).decode x <$>
      ProbOracleComp.simulate
        (QromOT.BatchOT.Global.CertifiedSimLower.replace QromOT.BatchOT.Global.BasisGates.load)
        (stampedRead sid k x) := by
  unfold publicRead stampedRead QromOT.BatchOT.Global.ReceiverBasisRead.readWord evalCall
  simp only [ProbOracleComp.simulate_bind, ProbOracleComp.simulate_query,
    ProbOracleComp.simulate_pure, ProbOracleComp.simulate_map, replace_xor]
  rw [stamp_load]
  simp only [QromOT.BatchOT.Global.CertifiedSimLower.replace, ProbOracleComp.simulate_query,
    Quantum.GlobalPort.stamp, map_bind, map_pure, bind_map_left]
  refine congrArg _ (funext fun _ => congrArg _ (funext fun _ => congrArg _ (funext fun a => ?_)))
  rw [stamp_load]
  rfl

/-- The gate width of an evaluation. -/
abbrev gateWidth (k : ℕ) : ℕ :=
  (encoding (Sid := Sid) k).address.width + (encoding (Sid := Sid) k).width

open Cslib.Encoding (delimit) in
/-- The request word of the adversary-origin evaluation. -/
def evalWord (Sid : Type) [Global.Session Sid] : List Bool :=
  delimit (Global.CertifiedSetupWords.originEnc Sid GlobalPort.Caller.adversary)

theorem ofFn_val (n : ℕ) : List.ofFn (fun i : Fin n => 0 + (i : ℕ)) = List.range n := by
  apply List.ext_getElem <;> simp

omit [DecidableEq Sid] in
theorem ofFn_simPos (k : ℕ) :
    (List.ofFn fun i : Fin (gateWidth (Sid := Sid) k) =>
      simPos (Sid := Sid) k (Function.Embedding.inl i)) = List.range (gateWidth (Sid := Sid) k) :=
  ofFn_val _

omit [DecidableEq Sid] in
theorem lentPositions_simPos (k : ℕ) :
    lentPositions (simPos (Sid := Sid) k)
      ((simLend (Sid := Sid) k) (.inr (GlobalPort.Caller.adversary, .eval)))
      Function.Embedding.inl = List.range (gateWidth (Sid := Sid) k) :=
  ofFn_val _

omit [DecidableEq Sid] in
/-- **The lowered stamped read** is one `readPort` call on the setup evaluation channel. -/
theorem lower_stampedRead (k limit : ℕ) (x : (shape k).Address) :
    List.ofFn <$> qLowerWith ((simWords (Sid := Sid)).atParam k) (simLend (Sid := Sid) k)
      (simPos (Sid := Sid) k) limit
      (ProbOracleComp.simulate
        (QromOT.BatchOT.Global.CertifiedSimLower.replace QromOT.BatchOT.Global.BasisGates.load)
        (stampedRead sid k x)) =
    readPort (Ch := (simWords (Sid := Sid)).Channel) (.inr false)
      (encProd encBits (encList encUnary) (evalWord Sid, List.range (gateWidth (Sid := Sid) k)))
      (List.range (gateWidth (Sid := Sid) k)) (encoding (Sid := Sid) k).address.width
      (word (encoding (Sid := Sid) k).address (sid, x) ++
        List.replicate (encoding (Sid := Sid) k).width false) := by
  unfold stampedRead evalCall
  rw [QromOT.BatchOT.Global.HonestQPTRead.lowered_stamped_read]
  have h0 : List.ofFn (0 : Fin (encoding (Sid := Sid) k).width → Bool) =
      List.replicate _ false := List.ofFn_const _ false
  rw [lentPositions_simPos, ofFn_simPos, List.ofFn_fin_append, h0]
  rfl

/-- **The typed coherent read** is the D0b decoder applied to the lowered stamped read. -/
theorem simTyped_eq (p : PPTParam 2) (x : (shape p.secParam).Address) :
    simTyped sid p x = (encoding (Sid := Sid) p.secParam).decode x <$>
      qLowerWith ((simWords (Sid := Sid)).atParam p.secParam) (simLend (Sid := Sid) p.secParam)
        (simPos (Sid := Sid) p.secParam) p.replyBound
        (ProbOracleComp.simulate
          (QromOT.BatchOT.Global.CertifiedSimLower.replace QromOT.BatchOT.Global.BasisGates.load)
          (stampedRead sid p.secParam x)) := by
  unfold simTyped simCall
  rw [← qLowerWith_map]
  exact congrArg _ (stamp_publicRead sid p.secParam p.corrupted x)

omit [DecidableEq Sid] in
/-- The address word of `(sid, x)` is the session word followed by the fetch word of `x`. -/
theorem address_fetchWord (k : ℕ) (x : (shape k).Address) :
    word (encoding (Sid := Sid) k).address (sid, x) =
      word Global.Session.wire sid ++ fetchWord k x := by
  obtain ⟨d, x⟩ := x
  rw [encoding_address_word, fetchWord_eq]
  simp only [List.append_assoc]

end QromOT.BatchOT.Grouped.Lattice.FourWay.SimFetch
