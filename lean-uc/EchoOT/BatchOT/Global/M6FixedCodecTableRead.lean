import EchoOT.BatchOT.Global.M6HonestQPTPlace
import EchoOT.BatchOT.Global.AuthenticatedLayout

/-! Fixed-bank native port reads over the compiled global answer word. -/
namespace EchoOT.BatchOT.Global.M6FixedCodec

open Cslib Cslib.Crypto.Protocols.UC.Quantum
open EchoOT.BatchOTq AuthenticatedLayout SessionRouting
open M6HonestQPTAddrWord Turing.MultiTapeTM ComputableInPolyTime

variable {P : Params} {Sid : Type} [Session Sid]

theorem take_pad (h : HashPort) (y : Word (h.outputBits P)) :
    (List.ofFn (GlobalLayout.pad (Sid := Sid) h y)).take (h.outputBits P) = List.ofFn y := by
  apply List.ext_getElem
  · simp only [List.length_take,List.length_ofFn]
    exact Nat.min_eq_left (by cases h <;> simp [HashPort.outputBits,GlobalLayout.answerBits,le_max_iff])
  · intro j hj hy
    have hy' : j < h.outputBits P := by simpa using hy
    simp only [List.getElem_take, List.getElem_ofFn]
    change Fin.append y (0 : Word ((GlobalLayout.layout P Sid).extra h))
      (((GlobalLayout.layout P Sid).wires h).symm ⟨j, _⟩) = y ⟨j,hy'⟩
    convert Fin.append_left y (0 : Word ((GlobalLayout.layout P Sid).extra h)) ⟨j,hy'⟩ using 2
    rfl

def fixedRead {X : Type} (sid : Sid) (h : HashPort) (eval : X → List Bool → List Bool)
    (x : X) (aw native : ℕ) (input : List Bool) : List Bool :=
  (eval x (place sid h aw input)).take native

theorem fixedRead_ppt {X Y : Type} {enc : X ↪ List Bool} {i : Y ↪ List Bool}
    (sid : Sid) (h : HashPort) {eval : X → List Bool → List Bool}
    (heval : ComputableInPolyTime (Function.uncurry eval) (encProd enc encBits) encBits)
    {x : Y → X} {aw native : Y → ℕ} {input : Y → List Bool}
    (hx : ComputableInPolyTime x i enc) (ha : ComputableInPolyTime aw i encUnary)
    (hn : ComputableInPolyTime native i encUnary) (hw : ComputableInPolyTime input i encBits) :
    ComputableInPolyTime (fun z => fixedRead sid h eval (x z) (aw z) (native z) (input z))
      i encBits :=
  bitsTakeWithInput (heval.comp (hx.prod (place_lift sid h ha hw))) hn

theorem fixedRead_exact {X : Type} {F : X → Params}
    (sid : Sid) (eval : X → List Bool → List Bool) (tab : (x : X) → Sid → FixedTables.Tables (F x))
    (exactEval : ∀ x (a : Key (F x)), eval x (List.ofFn (encodeAddress sid a)) =
      List.ofFn (encodeAnswer (Sid := Sid) a (readTables (tab x) (sid,a))))
    (x : X) (a : Key (F x)) (wa : Word (a.1.inputBits (F x)))
    (wr : Word (a.1.outputBits (F x)))
    (ha : GlobalLayout.encode sid a.1 wa = encodeAddress sid a)
    (hr : GlobalLayout.pad (Sid := Sid) a.1 wr =
      encodeAnswer (Sid := Sid) a (readTables (tab x) (sid,a))) :
    fixedRead sid a.1 eval x (GlobalLayout.addressBits (F x) Sid) (a.1.outputBits (F x))
      (List.ofFn wa) = List.ofFn wr := by
  unfold fixedRead
  rw [place_exact,ha,exactEval,← hr,take_pad]

end EchoOT.BatchOT.Global.M6FixedCodec
