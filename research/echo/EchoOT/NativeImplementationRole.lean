module

public import EchoOT.NativeImplementationSimulator
import all EchoOT.LocalUC

/-!
# Static corruption selection in the native simulator

The simulator reads the role from the actual public header. The two role
bits occur before the setup payload, so extracting them only needs the
first four bits of the uncapped input.
-/

public section

namespace EchoOT.NativeImplementation

open LocalUC Cslib.Quantum Turing.MultiTapeTM

@[expose] def receivedRoles (w : Word) : Bool × Bool :=
  ((w.drop 2).headD false, (w.drop 4).headD false)

theorem receivedRoles_native {O : Oracle} (I : Instance O) (S : Controller O)
    (n : ℕ) (C : Finset (Fin 2)) (pub : I.Public n) (mail : Mail)
    (recv : 4 ≤ S.receive.eval n) :
    receivedRoles (S.read n (LocalUC.frame (I.publicWord n C pub) mail)) =
      (decide ((0 : Fin 2) ∈ C), decide ((1 : Fin 2) ∈ C)) := by
  have reads (b₀ b₁ : Bool) (tail : Word) :
      receivedRoles (capped (S.receive.eval n) (true :: b₀ :: true :: b₁ :: tail)) =
        (b₀,b₁) := by
    obtain ⟨k,h⟩ := Nat.exists_eq_add_of_le recv
    rw [h]
    have count : 4 + k = k + 1 + 1 + 1 + 1 := by omega
    rw [count]
    rfl
  apply reads

theorem receivedRoles_polytime :
    ComputableInPolyTime receivedRoles encBits (encPair encBool encBool) := by
  have dropped (k : ℕ) : ComputableTidilyInPolyTime (fun w : Word => w.drop k) encBits encBits :=
    ComputableTidilyInPolyTime.bitsDropWithInput (ComputableInPolyTime.id' (encIn := encBits)).tidy
      (ComputableInPolyTime.const (encIn := encBits) (encOut := encUnary) k).tidy
  have role (k : ℕ) : ComputableInPolyTime (fun w : Word => (w.drop k).headD false) encBits encBool :=
    ((ComputableTidilyInPolyTime.headD (encA := encBool) (encL := encBits) false).comp
      (dropped k)).computableInPolyTime
  exact (role 2).prod (role 4)

/-- One uniform selector covers the two singleton corruptions and no
corruption. The input lengths and output lengths agree across its arms. -/
@[expose] def chooseRole {X : Type} (view : X → Word)
    (neither sender receiver : X → Word) (x : X) : Word :=
  match receivedRoles (view x) with
  | (true,false) => sender x
  | (false,true) => receiver x
  | _ => neither x

theorem chooseRole_polytime {X : Type} {enc : X ↪ Word}
    {view neither sender receiver : X → Word}
    (v : ComputableInPolyTime view enc encBits)
    (nn : ComputableInPolyTime neither enc encBits)
    (ss : ComputableInPolyTime sender enc encBits)
    (rr : ComputableInPolyTime receiver enc encBits) :
    ComputableInPolyTime (chooseRole view neither sender receiver) enc encBits := by
  let tag := encPair encBool encBool
  have read := receivedRoles_polytime.comp v
  have first : ComputableInPolyTime (fun p : Bool × Bool => p.1 && !p.2) tag encBool :=
    (ComputableTidilyInPolyTime.of_finite _).computableInPolyTime
  have second : ComputableInPolyTime (fun p : Bool × Bool => !p.1 && p.2) tag encBool :=
    (ComputableTidilyInPolyTime.of_finite _).computableInPolyTime
  refine (ComputableInPolyTime.ite' (first.comp read) ss
    (ComputableInPolyTime.ite' (second.comp read) rr nn)).of_enc_eq (fun x => ?_)
  cases h : receivedRoles (view x) with
  | mk a b => cases a <;> cases b <;> simp [chooseRole, h]

theorem chooseRole_native {O : Oracle} (I : Instance O) (S : Controller O)
    (n : ℕ) (C : Finset (Fin 2)) (pub : I.Public n) (mail : Mail)
    (receive : 4 ≤ S.receive.eval n) (allowed : C.card ≤ 1)
    {X : Type} (view neither sender receiver : X → Word) (x : X)
    (actual : view x = S.read n (LocalUC.frame (I.publicWord n C pub) mail)) :
    chooseRole view neither sender receiver x =
      if (0 : Fin 2) ∈ C then sender x else if (1 : Fin 2) ∈ C then receiver x else neither x := by
  unfold chooseRole
  rw [actual, receivedRoles_native I S n C pub mail receive]
  by_cases first : (0 : Fin 2) ∈ C <;> by_cases second : (1 : Fin 2) ∈ C
  · have both : 1 < C.card := Finset.one_lt_card.mpr ⟨0,first,1,second,by decide⟩
    exact (Nat.not_lt_of_ge allowed both).elim
  all_goals simp [first, second]

/-- Compile a single ordinary routine whose choice of code is driven by
the public role bits. Its callers use common input and output windows. -/
def WordRoutine.forRole (base : WordRoutine)
    (view sender receiver : OracleInputSize × Word → Word)
    (viewTime : ComputableInPolyTime view (encPair encOracleInputSize encBits) encBits)
    (senderTime : ComputableInPolyTime sender (encPair encOracleInputSize encBits) encBits)
    (receiverTime : ComputableInPolyTime receiver (encPair encOracleInputSize encBits) encBits) :
    WordRoutine where
  inputs := base.inputs
  outputs := base.outputs
  run := chooseRole view base.run sender receiver
  inputsTime := base.inputsTime
  outputsTime := base.outputsTime
  runTime := chooseRole_polytime viewTime base.runTime senderTime receiverTime

end EchoOT.NativeImplementation
