import QromOT.Efficiency.Oracle.Gate.Patch

/-! # Compiling the target and the subsequent public corrections together -/
namespace QromOT.BatchOT.CertifiedHash
open Cslib Global SessionRouting AuthenticatedLayout
open Turing.MultiTapeTM ComputableInPolyTime
open Cslib.Crypto.Protocols.UC

variable {A : Type} {P : A → Params} {Sid : A → Type}
  [∀ p, Session (Sid p)] [∀ p, DecidableEq (Sid p)]

abbrev DoubleParameters (A : Type) := ReplayParameters A × List Bool

def doubleEncoding (enc : A ↪ List Bool) : DoubleParameters A ↪ List Bool :=
  encProd (replayEncoding enc) encBits

abbrev doubleInput (P : A → Params) (Sid : A → Type) [∀ p, Session (Sid p)]
    (p : DoubleParameters A) := ReplayInputWidth P Sid p.1
abbrev doubleOutput (P : A → Params) (p : DoubleParameters A) := ReplayOutputWidth P p.1

noncomputable def doubleReply {s : A → ℕ} (sid : ∀ p, Sid p ↪ BitString (s p))
    (C : ∀ p, Codecs (P p)) (target : ∀ p, Sid p)
    (p : DoubleParameters A) (x : BitString (doubleInput P Sid p)) :
    BitString (doubleOutput P p) :=
  BitString.ofList _ (overlayEval (doubleInput P Sid p) (doubleOutput P p)
    p.2 (List.ofFn x) (replayWord sid C target (p.1, List.ofFn x)))

abbrev DoubleCircuit (enc : A ↪ List Bool) {s : A → ℕ} (sid : ∀ p, Sid p ↪ BitString (s p))
    (C : ∀ p, Codecs (P p)) (target : ∀ p, Sid p) :=
  Quantum.CleanXor.Family (doubleEncoding enc) (doubleInput P Sid) (doubleOutput P)
    (doubleReply sid C target)

theorem exists_doubleQuery {enc : A ↪ List Bool} {s : A → ℕ}
    (sid : ∀ p, Sid p ↪ BitString (s p)) (C : ∀ p, Codecs (P p))
    (target : ∀ p, Sid p)
    (ha : ComputableInPolyTime (fun p => GlobalLayout.addressBits (P p) (Sid p)) enc encUnary)
    (hb : ComputableInPolyTime (fun p => GlobalLayout.answerBits (P p)) enc encUnary)
    (hr : ComputableInPolyTime (routeWords sid C target) (encProd enc encBits) routeEncoding)
    (he : ComputableInPolyTime (encodeWords (Sid := Sid) C)
      (encProd (encProd enc encBits) encBits) encBits) :
    Nonempty (DoubleCircuit enc sid C target) := by
  let ed := doubleEncoding enc
  have hp : ComputableInPolyTime (fun p : DoubleParameters A => p.1.1.1) ed enc :=
    ((fst _ _).comp (fst _ _)).comp (fst _ _)
  have hi : ComputableInPolyTime (doubleInput P Sid) ed encUnary := ha.comp hp
  have ho : ComputableInPolyTime (doubleOutput P) ed encUnary := hb.comp hp
  have hfst := fst ed encBits
  have hx := snd ed encBits
  have hw := (polyTime_replayWord sid C target ha hb hr he).comp
    (((fst (replayEncoding enc) encBits).comp hfst).prod hx)
  exact Quantum.CleanXor.exists_family_getD hi ho
    (polyTime_overlayEval (hi.comp hfst) (ho.comp hfst)
      ((snd (replayEncoding enc) encBits).comp hfst) hx hw)

open Global.CertifiedFixed Global.CertifiedGate Global.AuthReceiverReplay

noncomputable def patchedInput {s : A → ℕ} (sid : ∀ p, Sid p ↪ BitString (s p))
    (C : ∀ p, Codecs (P p)) (target : ∀ p, Sid p) (p : A)
    {k : Bool → ℕ} (seeds : DomainSeed (sid p) (C p) k)
    (ch : CorruptSender.Lattice.Challenge (P p)) (st : DirectState (P p) (Sid p)) :
    DoubleParameters A :=
  let base := seedBase (sid p) (C p) (target p) seeds
  (((p, nativeBank (sid p) (C p) seeds),
      CertifiedReplay.frame (targetPatch (target p) base ch st.1.1)), CertifiedReplay.frame st.2)

theorem doubleReply_patched {s : A → ℕ} (sid : ∀ p, Sid p ↪ BitString (s p))
    (C : ∀ p, Codecs (P p)) (target : ∀ p, Sid p) (p : A)
    {k : Bool → ℕ} (seeds : DomainSeed (sid p) (C p) k)
    (ch : CorruptSender.Lattice.Challenge (P p)) (st : DirectState (P p) (Sid p)) :
    doubleReply sid C target (patchedInput sid C target p seeds ch st) =
      directReply (sid p) (C p) (target p) seeds ch st := by
  funext x
  let base := seedBase (sid p) (C p) (target p) seeds
  let d := targetPatch (target p) base ch st.1.1
  have h : replayReply sid C target
      ((p,nativeBank (sid p) (C p) seeds),CertifiedReplay.frame d) x =
      directBase (sid p) (C p) (target p) seeds ch st.1.1 x :=
    (replayReply_eq sid C target p seeds d x).trans
      (congrFun (targetPatch_correct (sid p) (C p) (target p) seeds ch st.1.1) x)
  unfold doubleReply
  erw [overlayEval_frame st.2 x]
  exact congrArg (fun y => (st.2.lookup x).getD 0 + y) h

end QromOT.BatchOT.CertifiedHash
