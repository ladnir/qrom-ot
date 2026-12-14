import EchoOT.BatchOT.Global.M7GatesNormalize
import EchoOT.BatchOT.Global.M7GatesCoord
import EchoOT.BatchOT.Global.M7FieldRead

/-! Recover the padded native reply from the binary coordinate output. -/

noncomputable section
set_option backward.isDefEq.respectTransparency false
namespace EchoOT.BatchOT.Global.M7Gates

open Cslib Cslib.Crypto.Protocols.UC.Quantum
open Turing.MultiTapeTM ComputableInPolyTime
open EchoOT.BatchOTq FS.Growing38 M7Field
open M6NetworkPorts (word)

def answerWord (R : Row) (k : ℕ) (i : ForeignSeed.Kind) (w : List Bool) : List Bool :=
  List.ofFn (BitString.ofList (replyCode R k i).width w) ++
    List.replicate (GlobalLayout.answerBits (params R k) - (replyCode R k i).width) false

theorem answerWord_ppt (R : Row) (i : ForeignSeed.Kind) {X : Type} {enc : X ↪ List Bool}
    {k : X → ℕ} {w : X → List Bool}
    (hk : ComputableInPolyTime k enc encUnary) (hw : ComputableInPolyTime w enc encBits) :
    ComputableInPolyTime (fun x => answerWord R (k x) i (w x)) enc encBits :=
  bitsAppend (normalize_ppt ((replyWidth R i).comp hk) hw)
    ((bitsReplicate false).comp (unary_sub' ((answerWidth R).comp hk) ((replyWidth R i).comp hk)))

private theorem reshape_coord {Sid : Type} (R : Row) (k : ℕ) (s : Sid) (i : ForeignSeed.Kind)
    (x : ForeignSeed.Arg (params R k) i) (w : List Bool) :
    ForeignSeed.reshape (fun (j : ForeignSeed.Cell (params R k) Sid) =>
      (coord R k j.1).reply (BitString.ofList _ w)) (s,key (params R k) i x) =
    val (params R k) i x ((coord R k i).reply (BitString.ofList _ w)) := by
  rcases i with d | (_ | (_ | _)) <;> rfl

theorem nativeEncode_eq {Sid : Type} [Session Sid] (R : Row) (k : ℕ) (s : Sid)
    (i : ForeignSeed.Kind) (x : ForeignSeed.Arg (params R k) i) (w : List Bool) :
    M6Hash.nativeEncode (Sid := Sid) (coord R k)
      (AuthenticatedLayout.encodeAddress s (key (params R k) i x)) w = answerWord R k i w := by
  rw [M6Hash.nativeEncode, AuthenticatedLayout.decodeAddress_encode]
  change List.ofFn (AuthenticatedLayout.encodeAnswer (Sid := Sid) (key (params R k) i x)
    (ForeignSeed.reshape (fun (j : ForeignSeed.Cell (params R k) Sid) =>
      (coord R k j.1).reply (BitString.ofList _ w)) (s,key (params R k) i x))) = _
  rw [reshape_coord, replyPadded]
  unfold answerWord
  congr 1
  change List.ofFn ((replyCode R k i).enc ((coord R k i).reply (BitString.ofList _ w))) = _
  congr 1
  exact (Equiv.ofBijective _ ⟨(replyCode R k i).enc.injective, replyFull R k i⟩).apply_symm_apply _

end EchoOT.BatchOT.Global.M7Gates
