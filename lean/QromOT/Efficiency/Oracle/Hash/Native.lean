import QromOT.Efficiency.Oracle.Hash.Dispatch
import QromOT.Efficiency.Oracle.Hash.Banks
import QromOT.Global.Authenticated.Tables

namespace QromOT.BatchOT.CertifiedHash
open Cslib Cslib.Crypto.Protocols.UC Global Global.AuthenticatedLayout SessionRouting

variable {P : Params} {Sid : Type} [Session Sid] [DecidableEq Sid]

abbrev Codecs (P : Params) :=
  ∀ i, Coordinates (ForeignSeed.Arg P i) (ForeignSeed.Result P i)

abbrev queryDomain := Bool × ForeignSeed.Kind

private theorem kindCard : Fintype.card queryDomain = 22 := by decide

/-- The leading bit selects the foreign bank. Each bank contains eleven domains. -/
noncomputable def domainIndex : queryDomain ≃ Fin 22 :=
  (Fintype.equivFin queryDomain).trans (finCongr kindCard)

def domainWidth {s : ℕ} (sid : Sid ↪ BitString s) (C : Codecs P)
    (d : queryDomain) : ℕ :=
  if d.1 then ((C d.2).withSession sid).fieldWidth else (C d.2).fieldWidth

abbrev DomainSeed {s : ℕ} (sid : Sid ↪ BitString s) (C : Codecs P) (k : Bool → ℕ) :=
  (d : queryDomain) → Fin (k d.1) → BinaryField (domainWidth sid C d)

/-- Address selection uses the actual native decoder, then selects target or foreign
coordinates. Invalid words never reach a polynomial evaluation. -/
noncomputable def nativeRoute {s : ℕ} (sid : Sid ↪ BitString s) (C : Codecs P)
    (targetSession : Sid) (raw : Word (GlobalLayout.addressBits P Sid)) : Route :=
  match decodeAddress raw with
  | none => (false, (0, []))
  | some p =>
    let cell := ForeignSeed.cell p
    if p.1 = targetSession then
      (true, (domainIndex (false, cell.1), List.ofFn ((C cell.1).address cell.2.2)))
    else
      (true, (domainIndex (true, cell.1),
        List.ofFn (((C cell.1).withSession sid).address cell.2)))

noncomputable def domainQuery {s : ℕ} (sid : Sid ↪ BitString s) (C : Codecs P)
    {k : Bool → ℕ} (seeds : DomainSeed sid C k) (d : queryDomain) : QueryData :=
  match d with
  | (false, i) =>
    let c := C i
    have hw : c.fieldWidth ≠ 0 := by unfold Coordinates.fieldWidth; omega
    addressQuery hw c.addressWidth c.replyWidth (seeds (false, i))
  | (true, i) =>
    let c := (C i).withSession sid
    have hw : c.fieldWidth ≠ 0 := by unfold Coordinates.fieldWidth; omega
    addressQuery hw c.addressWidth c.replyWidth (seeds (true, i))
/-- One seed bank in the physical circuit parameter, with no session enumeration. -/
noncomputable def nativeBank {s : ℕ} (sid : Sid ↪ BitString s) (C : Codecs P)
    {k : Bool → ℕ} (seeds : DomainSeed sid C k) : List QueryData :=
  List.ofFn fun i : Fin 22 => domainQuery sid C seeds (domainIndex.symm i)

omit [Session Sid] [DecidableEq Sid] in
private theorem nativeBank_getD {s : ℕ} (sid : Sid ↪ BitString s) (C : Codecs P)
    {k : Bool → ℕ} (seeds : DomainSeed sid C k) (d : queryDomain) :
    (nativeBank sid C seeds).getD (domainIndex d).val ((0, 0), ([], [])) =
      domainQuery sid C seeds d := by
  unfold nativeBank
  rw [List.getD_ofFn, Equiv.symm_apply_apply]
/-- Reuse the exact native reply encoder once the selected binary reply is decoded. -/
def nativeEncode (C : Codecs P) (raw : Word (GlobalLayout.addressBits P Sid))
    (reply : List Bool) : List Bool :=
  match decodeAddress raw with
  | none => []
  | some p =>
    List.ofFn (encodeAnswer (Sid := Sid) p.2
      (ForeignSeed.reshape (fun (i : ForeignSeed.Cell P Sid) => (C i.1).reply.toFun (fun j => reply.getD j.val false)) p))

omit [Session Sid] [DecidableEq Sid] in
theorem nativeBank_length {s : ℕ} (sid : Sid ↪ BitString s) (C : Codecs P)
    {k : Bool → ℕ} (seeds : DomainSeed sid C k) :
    (nativeBank sid C seeds).length = 22 := by simp [nativeBank]

theorem nativeRoute_invalid {s : ℕ} (sid : Sid ↪ BitString s) (C : Codecs P)
    (targetSession : Sid) (raw : Word (GlobalLayout.addressBits P Sid))
    (h : decodeAddress raw = none) :
    (nativeRoute sid C targetSession raw).1 = false := by simp [nativeRoute, h]

/-- Target and foreign polynomial choices, indexed by the actual native cells. -/
noncomputable def splitSeedTable {s : ℕ} (sid : Sid ↪ BitString s) (C : Codecs P)
    (targetSession : Sid) {k : Bool → ℕ} (seeds : DomainSeed sid C k) :
    ForeignSeed.Bank P Sid :=
  ForeignSeed.reshape fun i =>
    if i.2.1 = targetSession then
      (C i.1).hash.hash (fun _ => seeds (false, i.1)) i.2.2
    else
      ((C i.1).withSession sid).hash.hash (fun _ => seeds (true, i.1)) i.2

omit [Session Sid] [DecidableEq Sid] in
private theorem target_value {s : ℕ} (sid : Sid ↪ BitString s) (C : Codecs P)
    {k : Bool → ℕ} (seeds : DomainSeed sid C k) (i : ForeignSeed.Kind)
    (x : ForeignSeed.Arg P i) :
    (C i).reply.toFun (fun j => (queryEval
      (domainQuery sid C seeds (false, i), List.ofFn ((C i).address x))).getD j.val false) =
      (C i).hash.hash (fun _ => seeds (false, i)) x := by
  unfold domainQuery Coordinates.hash
  exact addressQuery_hash _ _ _ _ _ _ _

omit [Session Sid] [DecidableEq Sid] in
private theorem foreign_value {s : ℕ} (sid : Sid ↪ BitString s) (C : Codecs P)
    {k : Bool → ℕ} (seeds : DomainSeed sid C k) (i : ForeignSeed.Kind)
    (x : Sid × ForeignSeed.Arg P i) :
    (C i).reply.toFun (fun j => (queryEval
      (domainQuery sid C seeds (true, i),
        List.ofFn (((C i).withSession sid).address x))).getD j.val false) =
      ((C i).withSession sid).hash.hash (fun _ => seeds (true, i)) x := by
  unfold domainQuery Coordinates.hash
  exact addressQuery_hash _ _ _ _ _ _ _

/-- The complete dispatcher computes the actual native global answer. Malformed
raw addresses contribute zero, including malformed inner codec words. -/
theorem native_dispatch_eq {s : ℕ} (sid : Sid ↪ BitString s) (C : Codecs P)
    (targetSession : Sid) {k : Bool → ℕ} (seeds : DomainSeed sid C k)
    (raw : Word (GlobalLayout.addressBits P Sid)) :
    (fun j : Fin (GlobalLayout.answerBits P) => (routedEval (fun _ : Unit => nativeBank sid C seeds)
      (fun p => nativeRoute sid C targetSession (BitString.ofList _ p.2))
      (fun p => nativeEncode (Sid := Sid) C (BitString.ofList _ p.1.2) p.2)
      ((), List.ofFn raw)).getD j.val false) =
      Programmable.answer (GlobalLayout.layout P Sid)
        { tables := unpack (splitSeedTable sid C targetSession seeds) } raw := by
  rw [← answer_native]
  simp only [read_unpack, Quantum.ProgrammableRO.State.answer, routedEval]
  change (fun j : Fin (GlobalLayout.answerBits P) => (if (nativeRoute sid C targetSession (BitString.ofList _ (List.ofFn raw))).1 then
    let r := (nativeRoute sid C targetSession (BitString.ofList _ (List.ofFn raw))).2
    nativeEncode (Sid := Sid) C (BitString.ofList _ (List.ofFn raw))
      (queryEval ((nativeBank sid C seeds).getD r.1 ((0, 0), ([], [])), r.2))
    else []).getD j.val false) = _
  rw [BitString.ofList_ofFn]
  cases hd : decodeAddress raw with
  | none => simp [nativeRoute, hd, Quantum.CompressedOracle.typedTableAnswer]
  | some p =>
    have hi : (ForeignSeed.cell p).2.1 = p.1 := by
      rcases p with ⟨v, ⟨port, x⟩⟩
      cases port <;> rfl
    by_cases h : p.1 = targetSession
    · simp only [nativeRoute, hd, ite_eq_left h, ite_true, nativeBank_getD, nativeEncode,
        Quantum.CompressedOracle.typedTableAnswer, Quantum.ProgrammableRO.State.lookup,
        ProgrammableRO.empty, Option.getD_none]
      funext j
      rw [List.getD_ofFn]
      apply congrArg (fun v => encodeAnswer (Sid := Sid) p.2 v j)
      apply ForeignSeed.reshape_local
      simpa only [hi, ite_eq_left h] using
        target_value sid C seeds (ForeignSeed.cell p).1 (ForeignSeed.cell p).2.2
    · simp only [nativeRoute, hd, ite_eq_right h, ite_true, nativeBank_getD, nativeEncode,
        Quantum.CompressedOracle.typedTableAnswer, Quantum.ProgrammableRO.State.lookup,
        ProgrammableRO.empty, Option.getD_none]
      funext j
      rw [List.getD_ofFn]
      apply congrArg (fun v => encodeAnswer (Sid := Sid) p.2 v j)
      apply ForeignSeed.reshape_local
      simpa only [hi, ite_eq_right h] using
        foreign_value sid C seeds (ForeignSeed.cell p).1 (ForeignSeed.cell p).2

end QromOT.BatchOT.CertifiedHash
