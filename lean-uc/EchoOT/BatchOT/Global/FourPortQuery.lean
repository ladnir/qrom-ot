import EchoOT.BatchOT.Global.HashDomains

/-! # One atomic public query with a coherent session and table tag

Each target port acts on its native answer slice. The remaining public answer
wires join the reference during that call. Foreign addresses are passed in
full to a single independent evaluator. -/
noncomputable section
namespace EchoOT.BatchOT.Global.FourPort
open Cslib.Quantum EchoOT.BatchOTq FS SessionRouting
variable {P : Params} {a b : ℕ} {Sid Ref : Type} [DecidableEq Sid]
variable [Fintype Ref] [DecidableEq Ref]

/-- A wire permutation specifies the native answer slice and its unused wires.
The global address decoder may send a dummy local address on inactive branches. -/
structure Layout (P : Params) (Sid : Type) (a b : ℕ) where
  decode : Word a → Option (Sid × HashPort)
  address : (t : HashPort) → Word a → Word (t.inputBits P)
  extra : HashPort → ℕ
  wires : (t : HashPort) → Fin (t.outputBits P + extra t) ≃ Fin b

variable (L : Layout P Sid a b)

private def splitWord (t : HashPort) (y : Word b) := y ∘ L.wires t

private def joinWord (t : HashPort) (u : Word (t.outputBits P)) (v : Word (L.extra t)) : Word b :=
  Fin.append u v ∘ (L.wires t).symm

omit [DecidableEq Sid] in
private theorem join_split (t : HashPort) (y : Word b) :
    joinWord L t (xorInput (splitWord L t y)) (xorOutput (splitWord L t y)) = y := by
  rw [joinWord, append_xorInput_xorOutput]
  funext i
  simp [splitWord]

private def focus (t : HashPort) (ψ : Word (a+b) × Ref → ℂ)
    (v : Word (a+t.outputBits P) × (Word (L.extra t) × Ref)) : ℂ :=
  ψ (Fin.append (xorInput v.1) (joinWord L t (xorOutput v.1) v.2.1),v.2.2)

private def unfocus (t : HashPort) (v : Word (a+b) × Ref) :
    Word (a+t.outputBits P) × (Word (L.extra t) × Ref) :=
  let y := splitWord L t (xorOutput v.1)
  (Fin.append (xorInput v.1) (xorInput y),xorOutput y,v.2)

/-- The native routing circuit on arbitrary amplitudes in the caller's registers. -/
def native (st : FS.State P) (s : Sid) (t : HashPort) (ψ : Word (a+b) × Ref → ℂ) :=
  routed (fun x => decide (L.decode x = some (s,t))) (L.address t) (t.answer P st)
    (prepare (t.inputBits P) (focus L t ψ))

/-- Logical result of one physical port call. The clean-workspace identity
below justifies dropping its ancilla without any measurement. -/
def step (st : FS.State P) (s : Sid) (t : HashPort) (ψ : Word (a+b) × Ref → ℂ)
    (v : Word (a+b) × Ref) : ℂ :=
  query (fun x => if L.decode x = some (s,t) then t.answer P st (L.address t x) else 0)
    (focus L t ψ) (unfocus L t v)

omit [DecidableEq Sid] [Fintype Ref] [DecidableEq Ref] in
private theorem unfocus_focus_index (t : HashPort)
    (v : Word (a + t.outputBits P) × (Word (L.extra t) × Ref)) :
    unfocus L t (Fin.append (xorInput v.1) (joinWord L t (xorOutput v.1) v.2.1),v.2.2) = v := by
  have h (u : Word (t.outputBits P)) (w : Word (L.extra t)) :
      splitWord L t (joinWord L t u w) = Fin.append u w := by
    funext i
    simp [splitWord,joinWord]
  simp [unfocus,h]

/-- Each logical step in the four-port circuit is implemented by exactly one
ordinary native XOR evaluation. Both its address and plus scratch are restored. -/
theorem native_step (st : FS.State P) (s : Sid) (t : HashPort) (ψ : Word (a+b) × Ref → ℂ) :
    native L st s t ψ = prepare _ (focus L t (step L st s t ψ)) := by
  rw [native,routed_prepare]
  apply congrArg (prepare _)
  funext v
  simp only [focus,step,unfocus_focus_index,decide_eq_true_eq]

private def update (st : FS.State P) (t : HashPort) (v : Word (a+b)) : Word (a+b) :=
  let x := xorInput v
  let y := splitWord L t (xorOutput v)
  Fin.append x (joinWord L t (xorInput y + t.answer P st (L.address t x)) (xorOutput y))

private theorem step_apply (st : FS.State P) (s : Sid) (t : HashPort)
    (ψ : Word (a+b) × Ref → ℂ) (v : Word (a+b)) (r : Ref) :
    step L st s t ψ (v,r) =
      if L.decode (xorInput v) = some (s,t) then ψ (update L st t v,r) else ψ (v,r) := by
  by_cases h : L.decode (xorInput v) = some (s,t) <;>
    simp [step,unfocus,query_apply,xorMap,focus,h,update,join_split]

/-- Four target steps followed by one foreign evaluation on the public query.
The foreign evaluator receives the complete address, including SID and tag. -/
def circuit (st : FS.State P) (s : Sid) (foreign : Word a → Word b)
    (ψ : Word (a+b) × Ref → ℂ) :=
  query (fun x => if (L.decode x).any (fun p => decide (p.1 ≠ s)) then foreign x else 0)
    (step L st s .challenge (step L st s .first (step L st s .bind (step L st s .main ψ))))

/-- One public XOR word. The wire permutation places native answer bits in
their designated slots and fills all other bits with zero. -/
def direct (st : FS.State P) (s : Sid) (foreign : Word a → Word b) (x : Word a) : Word b :=
  match L.decode x with
  | none => 0
  | some (s',t) => if s' = s then joinWord L t (t.answer P st (L.address t x)) 0 else foreign x

omit [DecidableEq Sid] in
private theorem update_eq (st : FS.State P) (t : HashPort) (v : Word (a+b)) :
    update L st t v =
      xorMap (fun x => joinWord L t (t.answer P st (L.address t x)) 0) v := by
  unfold update xorMap
  apply congrArg (Fin.append (xorInput v))
  funext i
  obtain ⟨j,rfl⟩ := (L.wires t).surjective i
  refine Fin.addCases (fun k => ?_) (fun k => ?_) j <;>
    simp [joinWord,splitWord,xorInput,xorOutput,Pi.add_apply]

/-- The complete circuit equals a single coherent public gate on every joint
state with a finite reference. Neither the SID nor the table tag is measured. -/
theorem fourPorts_withReference (st : FS.State P) (s : Sid) (foreign : Word a → Word b)
    (ψ : Word (a+b) × Ref → ℂ) :
    circuit L st s foreign ψ = query (direct L st s foreign) ψ := by
  funext ⟨v,r⟩
  simp only [circuit, query_apply, step_apply]
  cases hd : L.decode (xorInput v) with
  | none =>
    simp [xorMap,hd,direct]
  | some pr =>
    rcases pr with ⟨s',t⟩
    by_cases hs : s' = s
    · subst s'
      cases t <;> simp [xorMap,hd,direct,update_eq]
    · simp [xorMap,hd,hs,direct]

end EchoOT.BatchOT.Global.FourPort
