import QromOT.Efficiency.Execution.ReplayStorage
import QromOT.Efficiency.Cost.BoolCost.Word
import QromOT.Efficiency.Cost.Basic

/-! # Reversible first-match scan for the replay correction -/

noncomputable section
set_option backward.isDefEq.respectTransparency false

namespace QromOT.BatchOT.Global.CertifiedReplay

open Cslib Cslib.Quantum Cslib.Crypto.Protocols.UC Cslib.Crypto.Protocols.UC.Quantum
open QromOT.BatchOTq AuthReceiverReplay SessionRouting

variable {a b n : ℕ}

private def Rows (a b : ℕ) : ℕ → Type
  | 0 => Bits 0
  | n + 1 => (Bits a × Bits b) × Rows a b n

private def rowCodec (a b : ℕ) : (n : ℕ) → Codec (Rows a b n)
  | 0 => Codec.bits 0
  | n + 1 => ((Codec.bits a).prod (Codec.bits b)).prod (rowCodec a b n)

private theorem rowCodec_width (a b n : ℕ) :
    (rowCodec a b n).width = n * (a + b) := by
  induction n with
  | zero => exact (Nat.zero_mul _).symm
  | succ n ih =>
    change a + b + (rowCodec a b n).width = _
    rw [ih, Nat.succ_mul, Nat.add_comm]

private def asRows : (d : List (Bits a × Bits b)) → Rows a b d.length
  | [] => Fin.elim0
  | r :: d => (r, asRows d)

private def scanRows : {n : ℕ} → Rows a b n → Bits a → Bits b
  | 0, _, _ => 0
  | _n + 1, ((key,value),tail), x => if key = x then value else scanRows tail x

private theorem asRows_lookup (d : List (Bits a × Bits b)) (x : Bits a) :
    scanRows (asRows d) x = (d.lookup x).getD 0 := by
  induction d with
  | nil => rfl
  | cons r d ih =>
    obtain ⟨key,val⟩ := r
    by_cases h : key = x
    · subst key
      simp [asRows, scanRows, List.lookup]
    · have he : (x == key) = false := beq_eq_false_iff_ne.mpr (Ne.symm h)
      simp [asRows, scanRows, List.lookup, h, he, ih]

private theorem wordEqCost :
    CostOn ((Codec.bits a).prod (Codec.bits a)) Codec.bool
      (fun p => decide (p.1 = p.2)) (6 * a + 1) := by
  refine ⟨_, eq_boolCost, ?_⟩
  intro x
  simp [Codec.bool, Codec.bits]

/-- Cost of a fixed scan with one word equality and one word multiplexer
per stored row, plus the all-zero miss value. -/
def scanGates (a b n : ℕ) : ℕ := 2 + n * (6 * a + 1 + 4 * b)

private theorem scanRows_cost (a b n : ℕ) :
    CostOn ((rowCodec a b n).prod (Codec.bits a)) (Codec.bits b)
      (fun z => scanRows z.1 z.2) (scanGates a b n) := by
  induction n with
  | zero =>
    simpa only [scanGates, Nat.zero_mul, Nat.add_zero] using
      (CostOn.const (A := (rowCodec a b 0).prod (Codec.bits a)) (B := Codec.bits b) (0 : Bits b)).congr
        (fun x => by rcases x with ⟨_,_⟩; rfl)
  | succ n ih =>
    let A := Codec.bits a
    let B := Codec.bits b
    let T := rowCodec a b n
    let Input := ((A.prod B).prod T).prod A
    have row : CostOn Input (A.prod B) (fun z => z.1.1) 0 :=
      CostOn.fst.comp CostOn.fst
    have key : CostOn Input A (fun z => z.1.1.1) 0 := CostOn.fst.comp row
    have val : CostOn Input B (fun z => z.1.1.2) 0 := CostOn.snd.comp row
    have tail : CostOn Input T (fun z => z.1.2) 0 := CostOn.snd.comp CostOn.fst
    have addr : CostOn Input A (fun z => z.2) 0 := CostOn.snd
    have test := (wordEqCost (a := a)).comp (key.pair addr)
    have rest := ih.comp (tail.pair addr)
    refine ((test.ite val rest).congr (fun ⟨⟨⟨_,_⟩,_⟩,_⟩ => ?_)).mono ?_
    · simp only [scanRows, decide_eq_true_eq]
    · change 0 + (6 * a + 1) + 0 + (0 + scanGates a b n) + 4 * b ≤ scanGates a b (n+1)
      simp only [scanGates, Nat.succ_mul]
      omega

/-- A single Boolean circuit acts on the encoded mutable cache and queried
address. Its reversible XOR implementation agrees with the actual replay
gate on every cache of the specified length. -/
theorem correction_xor_cost {P : Params} {Sid : Type} [Session Sid] (n : ℕ) :
    ∃ (f : Bits (n * (A P Sid + B P)) → Bits (A P Sid) → Bits (B P)),
      UCost (A P Sid + B P) (fun σ => xorGate (f σ)) (revCost (scanGates (A P Sid) (B P) n) (B P)) ∧
      ∃ (encode : ∀ d : Cache P Sid, d.length = n → Bits (n * (A P Sid + B P))),
        ∀ d hn, xorGate (f (encode d hn)) = xorGate (correction d) := by
  let a := A P Sid
  let b := B P
  let K := rowCodec a b n
  let m := n * (a + b)
  let e : Fin K.width ≃ Fin m := finCongr (rowCodec_width a b n)
  obtain ⟨g,hg,hg_spec⟩ := scanRows_cost a b n
  let f (σ : Bits m) (x : Bits a) := g (Fin.append (σ ∘ e) x)
  refine ⟨f, ?_, ?_⟩
  · apply UCost.xor
    have hw : BoolCost (fun x : Bits (m+a) =>
        x ∘ Fin.addCases (fun i => Fin.castAdd a (e i)) (Fin.natAdd m)) 0 :=
      BoolCost.wiring _
    have hg' := hg.comp hw
    refine (hg'.mono (Nat.zero_add _).le).congr fun x => ?_
    congr 1
    funext i
    refine Fin.addCases ?_ ?_ i
    · intro j
      simp [Function.comp_apply]
      exact (Fin.append_left (fun i : Fin K.width => x (Fin.castAdd a (e i)))
        (fun l : Fin a => x (Fin.natAdd m l)) j).symm
    · intro j
      simp [Function.comp_apply]
      exact (Fin.append_right (fun i : Fin K.width => x (Fin.castAdd a (e i)))
        (fun l : Fin a => x (Fin.natAdd m l)) j).symm
  · let enc (d : Cache P Sid) (hn : d.length = n) : Bits m :=
      K.enc (cast (congrArg (Rows a b) hn) (asRows d)) ∘ e.symm
    refine ⟨enc, fun d hn => ?_⟩
    congr 1
    funext x
    change g (Fin.append (enc d hn ∘ e) x) = correction d x
    have henc : enc d hn ∘ e = K.enc (cast (congrArg (Rows a b) hn) (asRows d)) := by
      funext i
      simp [enc, Function.comp_apply]
    rw [henc]
    have hc := hg_spec (cast (congrArg (Rows a b) hn) (asRows d),x)
    change g (Fin.append (K.enc (cast (congrArg (Rows a b) hn) (asRows d))) x) =
      scanRows (cast (congrArg (Rows a b) hn) (asRows d)) x at hc
    rw [hc]
    subst n
    exact asRows_lookup d x

end QromOT.BatchOT.Global.CertifiedReplay
