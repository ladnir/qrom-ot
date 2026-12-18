import QromOT.Grouped.Certified.Compile.Programs.SimReadsAux.Keys
import QromOT.Grouped.Certified.Compile.Programs.InspectAux.ExtractPPT

/-! # X1s2: the switched receiver tapes and the labels table on words

`Reads.allLabels K r d R` decrypts every group under every branch with the receiver tape
`branch K r (fun _ => a)`: the choices replaced by the constant branch `a`, the key coins by
`K i a`, the rest of `r` unchanged.

* `keysOf`, `branchRcvW`: the tape of `branch K r b` from the words of `r`, `K` (tape code
  `SimReadsAux.coinsCode`) and `b` (`branchRcvW_exact`); `constW`: the word of a constant branch
  vector (`constW_exact`).
* `gather_cube`: the word of the gather of gathers over `G`, then `A` (`finEnum`, `digitEnum`) is
  the word of the labels table in `cubeCode` (base-two branch order).
* `tweakCube`: the labels table `y i a j + S.bits a j • tweak γ` (`tweakCube_exact`).
-/
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1600000
set_option synthInstance.maxSize 4096

namespace QromOT.BatchOT.Grouped.Lattice.Certified.InspectAux
open Cslib Cslib.Quantum Cslib.Crypto Cslib.Probability
open Cslib.Crypto.Protocols.UC Cslib.Crypto.Protocols.UC.Quantum
open Turing.MultiTapeTM ComputableInPolyTime
open QromOT.BatchOTq QromOT.BatchOT.Grouped.Shape QromOT.BatchOT.Grouped.Shape.Encoding
open QromOT.BatchOT.Global.CertifiedNetworkPorts (word)
open QromOT.BatchOT.Global.CertifiedPartyUniform (length_word word_prod width_pi)
open FS.Growing FourWay
open FourWay.LayoutKernel (blockWord blockWord_ppt block_pi branchIndex branchIndex_ppt
  branchIndex_digit bits_width')
open FourWay.LinearWord (tweakWord tweakWord_ppt tweakWord_exact maskAddWord maskAddWord_ppt
  maskAddWord_exact)
open SimReadsAux (cBlock cBlock_exact coinsCode)
open CheckAux (receiver_word rcvChoice_length pi_flatMap loop_ppt)
open FS.Asym.Narrow.Overlay.Sender.Delivery (branchBit)

/-! ### The switched receiver tape -/

theorem choice_block (k : ℕ) (b : Fin (n k) → Layout.Digit) (g : Fin (n k)) :
    blockWord 2 g (word (State.rcvChoice k) b) = word digitCode (b g) := by
  have h := block_pi digitCode b g
  rwa [show digitCode.width = 2 from bits_width' 2] at h

/-- The key coins `K g (b g)`, group by group, from the coin word and the branch-vector word. -/
def keysOf (k : ℕ) (Kw bw : List Bool) : List Bool :=
  (List.range (n k)).flatMap fun g => cBlock k Kw g (branchIndex (blockWord 2 g bw))

theorem keysOf_exact (k : ℕ) (K : (shape k).G → (shape k).A → (batch k).KeyCoins)
    (b : (shape k).G → (shape k).A) :
    keysOf k (word (coinsCode k) K) (word (State.rcvChoice k) b) =
      word (State.rcvKey k) (fun i => K i (b i)) := by
  refine pi_flatMap (bitsCode (kcSize k)) (fun i => K i (b i)) _ fun g => ?_
  rw [choice_block, branchIndex_digit]
  have h := cBlock_exact k K g (Wire.branchEquiv (b g))
  rwa [Equiv.symm_apply_apply] at h

/-- **The tape of `branch K r b`**: the branch vector, the selected key coins, the rest of `r`. -/
def branchRcvW (k : ℕ) (rw Kw bw : List Bool) : List Bool :=
  bw ++ (keysOf k Kw bw ++ rw.drop (n k * 2 + n k * kcSize k))

theorem rcvKey_length (k : ℕ) (c : Fin (n k) → Bits (kcSize k)) :
    (word (State.rcvKey k) c).length = n k * kcSize k := by
  rw [length_word]
  change n k * (bitsCode (kcSize k)).width = _
  rw [bits_width']

theorem drop_two (x y z : List Bool) {a b : ℕ} (ha : x.length = a) (hb : y.length = b) :
    (x ++ (y ++ z)).drop (a + b) = z := by
  subst ha hb
  rw [List.drop_append, List.drop_eq_nil_of_le (by omega), Nat.add_sub_cancel_left,
    List.drop_left, List.nil_append]

theorem branchRcvW_exact (k : ℕ) (K : (shape k).G → (shape k).A → (batch k).KeyCoins)
    (r : (shape k).Receiver) (b : (shape k).G → (shape k).A) :
    branchRcvW k (word (State.receiver k) r) (word (coinsCode k) K) (word (State.rcvChoice k) b) =
      word (State.receiver k) (branch K r b) := by
  rw [branchRcvW, keysOf_exact, receiver_word k (branch K r b), receiver_word k r,
    drop_two _ _ _ (rcvChoice_length k r.choice) (rcvKey_length k r.key)]
  rfl

/-- The word of the constant branch vector `fun _ => a` from the word of `a`. -/
def constW (m : ℕ) (aw : List Bool) : List Bool := (List.range m).flatMap fun _ => aw

theorem constW_exact (k : ℕ) (a : Layout.Digit) :
    constW (n k) (word digitCode a) = word (State.rcvChoice k) (fun _ : Fin (n k) => a) :=
  pi_flatMap digitCode (fun _ : Fin (n k) => a) _ fun _ => rfl

section PPT
variable {I : Type} {e : I ↪ List Bool} {k : I → ℕ}

theorem keysOf_ppt {Kw bw : I → List Bool} (hk : ComputableInPolyTime k e encUnary)
    (hK : ComputableInPolyTime Kw e encBits) (hb : ComputableInPolyTime bw e encBits) :
    ComputableInPolyTime (fun x => keysOf (k x) (Kw x) (bw x)) e encBits := by
  have p := ComputableInPolyTime.fst e encUnary
  have t := ComputableInPolyTime.snd e encUnary
  have wC : ComputableInPolyTime (fun k => (bitsCode (kcSize k)).width) encUnary encUnary :=
    Wire.width_bits kcSize_ppt
  have wB : ComputableInPolyTime (fun k => (Wire.branches (bitsCode (kcSize k))).width)
      encUnary encUnary := Wire.width_branches (Wire.width_bits kcSize_ppt)
  have hi := branchIndex_ppt (blockWord_ppt (const 2) t (hb.comp p))
  exact loop_ppt (f := fun q : I × ℕ =>
      cBlock (k q.1) (Kw q.1) q.2 (branchIndex (blockWord 2 q.2 (bw q.1)))) (n_ppt.comp hk)
    (blockWord_ppt (wC.comp (hk.comp p)) hi (blockWord_ppt (wB.comp (hk.comp p)) t (hK.comp p)))

theorem branchRcvW_ppt {rw Kw bw : I → List Bool} (hk : ComputableInPolyTime k e encUnary)
    (hr : ComputableInPolyTime rw e encBits) (hK : ComputableInPolyTime Kw e encBits)
    (hb : ComputableInPolyTime bw e encBits) :
    ComputableInPolyTime (fun x => branchRcvW (k x) (rw x) (Kw x) (bw x)) e encBits :=
  bitsAppend hb (bitsAppend (keysOf_ppt hk hK hb) (bitsDropWithInput hr
    (unary_add' (unary_mul' (n_ppt.comp hk) (const 2)) (unary_mul' (n_ppt.comp hk)
      (kcSize_ppt.comp hk)))))

theorem constW_ppt {m : I → ℕ} {aw : I → List Bool} (hm : ComputableInPolyTime m e encUnary)
    (ha : ComputableInPolyTime aw e encBits) :
    ComputableInPolyTime (fun x => constW (m x) (aw x)) e encBits :=
  loop_ppt (f := fun q : I × ℕ => aw q.1) hm (ha.comp (ComputableInPolyTime.fst e encUnary))

end PPT

/-! ### The gathered labels table -/

theorem pi_congr_word {X : Type} {c c' : BitCode X} (h : ∀ x, word c x = word c' x) (m : ℕ)
    (v : Fin m → X) : word (c.pi m) v = word (c'.pi m) v := by
  rw [QromOT.BatchOT.Global.SimQPT.packed_vector, QromOT.BatchOT.Global.SimQPT.packed_vector]
  simp only [h]

/-- A gather over the four branches in `digitEnum` order is a `Wire.branches` tuple. -/
theorem branches_gather {X : Type} (c : BitCode X) (f : Layout.Digit → X) :
    word (BodyAux.gatherCode c digitEnum) f = word (Wire.branches c) f := by
  change word (c.pi (Fintype.card Layout.Digit)) (f ∘ digitEnum.symm) =
    word (c.pi (2 ^ 2)) (f ∘ Wire.branchEquiv.symm)
  rw [LayoutKernel.pi_cast_word c (show 2 ^ 2 = Fintype.card Layout.Digit by simp)]
  rfl

/-- **The gathered decryptions are the labels table** in `cubeCode`. -/
theorem gather_cube (k : ℕ) (y : Fin (n k) → Layout.Digit → Fin 2 → (batch k).L) :
    word (BodyAux.gatherCode (BodyAux.gatherCode ((batch k).labCode.pi 2) digitEnum)
      (finEnum (n k))) y = word (cubeCode k) y := by
  refine (CheckAux.gather_word _ _ _).trans ?_
  exact pi_congr_word (branches_gather _) _ _

/-! ### The tweaked labels -/

theorem branch_testBit : ∀ (t : Fin (2 ^ 2)) (j : Fin 2),
    (t : ℕ).testBit j = branchBit (Wire.branchEquiv.symm t j) := by
  decide

/-- The labels table `y i a j + a j • tweak γ` from the gathered table and the tweak answer. -/
def tweakCube (k : ℕ) (yw τw : List Bool) : List Bool :=
  (List.range (n k)).flatMap fun g => (List.range (2 ^ 2)).flatMap fun t =>
    (List.range 2).flatMap fun j => maskAddWord (labAt k yw g t j) (t.testBit j) (tweakWord τw)

theorem tweakCube_exact (k : ℕ) (y : (shape k).G → (shape k).A → (shape k).I → (batch k).L)
    (γ : (batch k).TweakVal) :
    tweakCube k (word (cubeCode k) y) (word (answerCode k .tweak) γ) =
      word (cubeCode k) (fun i a j => y i a j + (shape k).bits a j • (batch k).tweak γ) := by
  refine pi_flatMap (Wire.branches ((batch k).labCode.pi 2)) _ _ fun g => ?_
  refine (pi_flatMap ((batch k).labCode.pi 2) _ _ fun t => ?_).trans rfl
  refine pi_flatMap (batch k).labCode _ _ fun j => ?_
  have h := labAt_exact k y g (Wire.branchEquiv.symm t) j
  rw [Equiv.apply_symm_apply] at h
  rw [h, branch_testBit, tweakWord_exact]
  exact maskAddWord_exact (m := label k) _ _ _

theorem tweakCube_ppt {I : Type} {e : I ↪ List Bool} {k : I → ℕ} {yw τw : I → List Bool}
    (hk : ComputableInPolyTime k e encUnary) (hy : ComputableInPolyTime yw e encBits)
    (hτ : ComputableInPolyTime τw e encBits) :
    ComputableInPolyTime (fun x => tweakCube (k x) (yw x) (τw x)) e encBits := by
  have p₁ := ComputableInPolyTime.fst e encUnary
  have p₂ := ComputableInPolyTime.fst (encProd e encUnary) encUnary
  have p₃ := ComputableInPolyTime.fst (encProd (encProd e encUnary) encUnary) encUnary
  have q₃ := p₁.comp (p₂.comp p₃)
  have g₃ := (ComputableInPolyTime.snd e encUnary).comp (p₂.comp p₃)
  have t₃ := (ComputableInPolyTime.snd (encProd e encUnary) encUnary).comp p₃
  have j₃ := ComputableInPolyTime.snd (encProd (encProd e encUnary) encUnary) encUnary
  have hb : ComputableInPolyTime (fun z : ((I × ℕ) × ℕ) × ℕ => z.1.2.testBit z.2)
      (encProd (encProd (encProd e encUnary) encUnary) encUnary) encBool :=
    binary_testBit (unary_to_binary.comp t₃) j₃
  exact loop_ppt (f := fun q : I × ℕ => (List.range (2 ^ 2)).flatMap fun t =>
      (List.range 2).flatMap fun j =>
        maskAddWord (labAt (k q.1) (yw q.1) q.2 t j) (t.testBit j) (tweakWord (τw q.1)))
    (n_ppt.comp hk)
    (loop_ppt (f := fun q : (I × ℕ) × ℕ => (List.range 2).flatMap fun j =>
        maskAddWord (labAt (k q.1.1) (yw q.1.1) q.1.2 q.2 j) (q.2.testBit j) (tweakWord (τw q.1.1)))
      (const _)
      (loop_ppt (f := fun z : ((I × ℕ) × ℕ) × ℕ =>
          maskAddWord (labAt (k z.1.1.1) (yw z.1.1.1) z.1.1.2 z.1.2 z.2) (z.1.2.testBit z.2)
            (tweakWord (τw z.1.1.1)))
        (const _)
        (maskAddWord_ppt (labAt_ppt (hk.comp q₃) (hy.comp q₃) g₃ t₃ j₃) hb
          (tweakWord_ppt (hτ.comp q₃)))))

end QromOT.BatchOT.Grouped.Lattice.Certified.InspectAux
