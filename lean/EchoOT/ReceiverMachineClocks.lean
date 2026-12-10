module

public import EchoOT.ReceiverMachineBudget
import all EchoOT.ReceiverMachinePorts
import all EchoOT.LocalUC

/-!
# Clock adequacy for the native split-echo ports

With the certified number of private ticks available, every encoded operation starts
before the side clock expires. The environment's clock and control owner are preserved.
-/
public section
namespace EchoOT.ReceiverMachine.Budget
open LocalUC Ports

private structure Advance {O : Oracle} {n : ℕ} {T : Type} (s t : Cursor O n T) (k : ℕ) : Prop where
  owner : t.next = s.next
  environment : t.envLeft = s.envLeft
  remaining : s.sideLeft ≤ t.sideLeft + k

private theorem Advance.trans {O : Oracle} {n : ℕ} {T : Type} {s t u : Cursor O n T} {k l : ℕ}
    (a : Advance s t k) (b : Advance t u l) : Advance s u (k+l) :=
  ⟨b.owner.trans a.owner, b.environment.trans a.environment, by have := a.remaining; have := b.remaining; omega⟩

private theorem Advance.weaken {O : Oracle} {n : ℕ} {T : Type} {s t : Cursor O n T} {k l : ℕ}
    (a : Advance s t k) (le : k ≤ l) : Advance s t l :=
  ⟨a.owner, a.environment, by have := a.remaining; omega⟩

variable {K A V Pad : ℕ → Type} (L : ProofDomains.Family K A V Pad)
  [∀ n, Fintype (K n)] [∀ n, Nonempty (K n)] [∀ n, Fintype (V n)] [∀ n, Nonempty (V n)]
variable (n : ℕ) (I : Instance L.oracle) (pub : I.Public n)
local notation "LiveS" => Live L n I pub
private theorem read_step (s : LiveS) : Advance s (readAt L n I pub s) 1 := by
  rw [readAt_eq]; exact ⟨rfl,rfl,by dsimp; omega⟩
private theorem write_step (s : LiveS) (a : L.oracle.Address n) (v : L.oracle.Value n a) :
    Advance s (writeAt L n I pub a v s) 1 := by
  rw [writeAt_eq]; exact ⟨rfl,rfl,by dsimp; omega⟩
private theorem party_clock (s : LiveS) (q : Ideal.Input (Msg L n I pub)) :
    Advance s (sideStep (I.ideal n {1} pub) s (.party 1 ((I.partyInput n pub).encode q))) 1 := by
  simp only [Instance.ideal, sideStep, routeWord, Codec.decode_encode, call, acknowledge]
  exact ⟨rfl,rfl,by dsimp; omega⟩
private theorem release_clock (s : LiveS) : Advance s (releaseAt L n I pub s) 1 := by
  simp only [releaseAt, Instance.ideal, sideStep, Codec.decode_encode, call, acknowledge]
  exact ⟨rfl,rfl,by dsimp; omega⟩

def liveProof {X : Type} (s : LiveS) : ProofInterface.Action (A n) (V n) true X → Prop
  | .done _ => True
  | .read a next => 0 < s.sideLeft ∧ liveProof (readAt L n I pub s)
      (next (L.proofAnswer n a (s.table (L.proofAddress n a))))
  | .program _ a v next => 0 < s.sideLeft ∧ liveProof
      (writeAt L n I pub (L.proofAddress n a) ((L.proofAnswer n a).symm v) s) next

def live {X : Type} (s : LiveS) : Program (K n) (A n) (V n) (Msg L n I pub) X → Prop
  | .done _ => True
  | .mr k next => 0 < s.sideLeft ∧ live (readAt L n I pub s)
      (next (L.mrAnswer n k (s.table (L.mrAddress n k))))
  | .proof act next => liveProof L n I pub s act ∧
      let (z,t) := runProof L n I pub s act; live t (next z)
  | .choose b next => 0 < s.sideLeft ∧ live (chooseAt L n I pub b s) next
  | .release next => 0 < s.sideLeft ∧ let t := releaseAt L n I pub s
                                      live t (next ((response I.idealReply t.mail).getD .waiting))
  | .poll next => 0 < s.sideLeft ∧ let t := pollAt L n I pub s
                                   live t (next (response (I.partyOutput n pub) t.mail))

private theorem proof_clock {X : Type} {k : ℕ} {p : ProofInterface.Action (A n) (V n) true X}
    (cap : p.within k) (s : LiveS) (enough : k ≤ s.sideLeft) :
    liveProof L n I pub s p ∧ Advance s (runProof L n I pub s p).2 k := by
  induction p generalizing k s with
  | done => exact ⟨trivial,rfl,rfl,by simp [runProof]⟩
  | read a next ih =>
    cases k with
    | zero => exact False.elim cap
    | succ k =>
      have first := read_step L n I pub s
      let val := L.proofAnswer n a (s.table (L.proofAddress n a))
      have tail := ih val (cap val) (readAt L n I pub s) (by have := first.remaining; omega)
      exact ⟨⟨by omega,tail.1⟩,by simpa only [runProof, Nat.add_comm 1] using first.trans tail.2⟩
  | program _ a v next ih =>
    cases k with
    | zero => exact False.elim cap
    | succ k =>
      have first := write_step L n I pub s (L.proofAddress n a) ((L.proofAnswer n a).symm v)
      have tail := ih cap (writeAt L n I pub (L.proofAddress n a) ((L.proofAnswer n a).symm v) s)
        (by have := first.remaining; omega)
      exact ⟨⟨by omega,tail.1⟩,by simpa only [runProof, Nat.add_comm 1] using first.trans tail.2⟩

private theorem run_clock {X : Type} {k : ℕ} {p : Program (K n) (A n) (V n) (Msg L n I pub) X}
    (cap : Calls p k) (s : LiveS) (enough : k ≤ s.sideLeft) :
    live L n I pub s p ∧ Advance s (run L n I pub s p).2 k := by
  induction cap generalizing s with
  | done => exact ⟨trivial,rfl,rfl,by simp [run]⟩
  | mr a next h ih =>
    have first := read_step L n I pub s
    have tail := ih (L.mrAnswer n a (s.table (L.mrAddress n a))) (readAt L n I pub s)
      (by have := first.remaining; omega)
    exact ⟨⟨by omega,tail.1⟩,by simpa only [run, Nat.add_comm 1] using first.trans tail.2⟩
  | @proof ka kb Y action next h tail ih =>
    have first := proof_clock L n I pub h s (by omega)
    have second := ih (runProof L n I pub s action).1 (runProof L n I pub s action).2
      (by have := first.2.remaining; omega)
    exact ⟨⟨first.1,second.1⟩,first.2.trans second.2⟩
  | choose b h ih =>
    have first : Advance s (chooseAt L n I pub b s) 1 := party_clock L n I pub s (.choose b)
    have tail := ih (chooseAt L n I pub b s) (by have := first.remaining; omega)
    exact ⟨⟨by omega,tail.1⟩,by simpa only [run, Nat.add_comm 1] using first.trans tail.2⟩
  | release next h ih =>
    have first := release_clock L n I pub s
    have tail := ih ((response I.idealReply (releaseAt L n I pub s).mail).getD .waiting)
      (releaseAt L n I pub s) (by have := first.remaining; omega)
    exact ⟨⟨by omega,tail.1⟩,by simpa only [run, Nat.add_comm 1] using first.trans tail.2⟩
  | poll next h ih =>
    have first : Advance s (pollAt L n I pub s) 1 := party_clock L n I pub s .poll
    have tail := ih (response (I.partyOutput n pub) (pollAt L n I pub s).mail)
      (pollAt L n I pub s) (by have := first.remaining; omega)
    exact ⟨⟨by omega,tail.1⟩,by simpa only [run, Nat.add_comm 1] using first.trans tail.2⟩
  | weaken h le ih =>
    have tail := ih s (le.trans enough)
    exact ⟨tail.1,tail.2.weaken le⟩

theorem all_ports_live {X : Type} {k : ℕ} {p : Program (K n) (A n) (V n) (Msg L n I pub) X}
    (cap : Calls p k) (s : LiveS) (enough : k ≤ s.sideLeft) :
    let t := (run L n I pub s p).2
    live L n I pub s p ∧ t.next = s.next ∧ t.envLeft = s.envLeft ∧ s.sideLeft ≤ t.sideLeft + k := by
  have h := run_clock L n I pub cap s enough
  exact ⟨h.1,h.2.owner,h.2.environment,h.2.remaining⟩

end EchoOT.ReceiverMachine.Budget
