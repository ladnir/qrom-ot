import EchoOT.BatchOT.Global.M6ReadOrder
import EchoOT.BatchOT.Global.ReceiverPhysicalActions
import EchoOT.BatchOT.Global.ReceiverHonestReads
import EchoOT.BatchOT.Global.ReceiverProgramming

/-! # The two honest-packet hybrids as physical global-oracle programs

Only the salt, sender coins, and candidate digest are private inputs. The
program finds its packet and tags by reading their finite dependency sets
through the stock global setup. The two modes share the same write site.
-/

noncomputable section
namespace EchoOT.BatchOT.Global.ReceiverHonestProgram

open Cslib Cslib.Quantum Cslib.Crypto.Protocols.UC Cslib.Crypto.Protocols.UC.Quantum
open EchoOT.BatchOT EchoOT.BatchOTq Compact Programmable SessionRouting ReceiverPhysicalTrigger

variable {P : Params} {Sid : Type} [DecidableEq Sid]
abbrev Code (P : Params) := ProbOracleComp (ActionSpec P)

def get (h : HashPort) (x : Word (h.inputBits P)) : Code P (Word (h.outputBits P)) :=
  ProbOracleComp.query (spec := ActionSpec P) (.inl ⟨h,x⟩)

def cells (xs : List P.Addr) (dflt : P.Table) : Code P P.Table := do
  match xs with
  | [] => return dflt
  | x :: tail =>
    let y ← get .main (code P.Addr x)
    let v := (Function.partialInv (mainEnc P x) y).getD (dflt x)
    cells tail (Function.update dflt x v)

theorem cells_eval (sid : Sid) (g : State P Sid) (xs : List P.Addr) (dflt : P.Table) :
    ProbOracleComp.runWith (algebraic sid) (cells xs dflt) g =
      PMF.pure (overlay xs (g.tables sid).main dflt,g) := by
  induction xs generalizing dflt with
  | nil =>
    rw [cells,ProbOracleComp.runWith_pure]
    congr 2
  | cons x xs ih =>
    simp only [cells,get,ProbOracleComp.runWith_bind,ProbOracleComp.runWith_query,algebraic,
      PMF.pure_bind,ReceiverBasisRead.portAnswer_main_decode,Option.getD_some,ih]
    congr 2
    funext z
    by_cases hz : z ∈ xs
    · simp [overlay,hz]
    · by_cases he : z = x
      · subst z
        simp [overlay,hz]
      · simp [overlay,hz,he]

def readValue {α : Type} (dflt : P.Table) (A : Finset P.Addr) (B : P.Table → Finset P.Addr)
    (f : P.Table → α) : Code P α := do
  let t ← cells (readOrder A) dflt
  let u ← cells (readOrder (B t)) t
  return f u

theorem readValue_eval {α : Type} (sid : Sid) (g : State P Sid) (dflt : P.Table)
    (A : Finset P.Addr) (B : P.Table → Finset P.Addr) (f : P.Table → α)
    (hB : ∀ t, (∀ x ∈ A, t x = (g.tables sid).main x) → B t = B (g.tables sid).main)
    (hf : ∀ t, (∀ x ∈ A, t x = (g.tables sid).main x) →
      (∀ x ∈ B (g.tables sid).main, t x = (g.tables sid).main x) → f t = f (g.tables sid).main) :
    ProbOracleComp.runWith (algebraic sid) (readValue dflt A B f) g = PMF.pure (f (g.tables sid).main,g) := by
  let T := (g.tables sid).main
  have h₁ : ∀ x ∈ A, overlay A.toList T dflt x = T x := fun _ hx => overlay_of_mem (Finset.mem_toList.mpr hx)
  have hs := hB _ h₁
  simp only [readValue,ProbOracleComp.runWith_bind,cells_eval,PMF.pure_bind,ProbOracleComp.runWith_pure,overlay_readOrder]
  congr 2
  apply hf
  · intro x hx
    by_cases hm : x ∈ (B (overlay A.toList T dflt)).toList
    · exact overlay_of_mem hm
    · exact (ite_eq_right hm).trans (h₁ x hx)
  · intro x hx
    exact overlay_of_mem (Finset.mem_toList.mpr (hs ▸ hx))

def binding (p : P.Packet) : Code P (BitVec P.wb) := do
  let y ← get .bind (code P.Packet p)
  return (bitVecEquiv P.wb).symm y

def digestFor (prog : Bool) (h : BitVec P.wb) (p : P.Packet) : Code P (BitVec P.wb) :=
  if prog then pure h else binding p

def first (K : P.Flight1) : Code P (BitVec P.wb) := do
  let y ← get .first (code P.Flight1 K)
  return (bitVecEquiv P.wb).symm y

def program [Nonempty P.Seed] (prog : Bool) (c : SendCoins P) (h : BitVec P.wb) (dflt : P.Table)
    (K : P.Flight1) : Code P (Option (P.Flight4 × P.L)) := do
  let p ← readValue dflt (packetReads K) (packetReads₂ K) (fun T => Sender.packet T c K)
  let digest ← digestFor prog h p
  let d ← first K
  let y ← get .challenge (code (FS.Digests P) (d,digest))
  let ρ := (decode P.Seed y).getD (Classical.choice ‹Nonempty P.Seed›)
  let td ← readValue dflt (tagReads ρ) (tagReads₂ c ρ)
    (fun T => (Sender.tags T c ρ, Sender.delta T c ρ))
  let ok ← ProbOracleComp.query (spec := ActionSpec P) (.inr (p,digest))
  return if ok then some ((p,td.1),td.2) else none

/-- Exact activation, on every incoming setup state (including spent or
conflicting authorizations). The salt, ciphertexts and old or fresh digest
are all those of the quantified programming comparison. -/
theorem program_eval [Nonempty P.Seed] (prog : Bool) (sid : Sid) (g : State P Sid)
    (c : SendCoins P) (h : BitVec P.wb) (dflt : P.Table) (K : P.Flight1) :
    let D : ReceiverProgramming.Draw P Sid := ⟨g.tables,c,(g.tables sid).bind,h⟩
    let req := ReceiverProgramming.source prog sid D c.η K
    let w := installFresh g sid (.receiver req.1 req.2)
    ProbOracleComp.runWith (algebraic sid) (program prog c h dflt K) g =
      PMF.pure (ReceiverProgramming.release prog sid D c.η K w.1,w.2) := by
  dsimp only
  have pk := readValue_eval sid g dflt (packetReads K) (packetReads₂ K) (fun T => Sender.packet T c K)
    (fun _ h₁ => packetReads₂_congr K h₁) (fun _ h₁ h₂ => packet_congr c K h₁ h₂)
  have tag (ρ : P.Seed) := readValue_eval sid g dflt (tagReads ρ) (tagReads₂ c ρ)
    (fun T => (Sender.tags T c ρ,Sender.delta T c ρ)) (fun _ h₁ => tagReads₂_congr c ρ h₁)
    (fun _ h₁ h₂ => tags_congr c ρ h₁ h₂)
  cases prog <;> simp only [program,digestFor,binding,first,Bool.false_eq_true,ite_false,ite_true,get,
    ProbOracleComp.runWith_bind,ProbOracleComp.runWith_query,
    ProbOracleComp.runWith_pure,pk,tag,algebraic,PMF.pure_bind,
    ReceiverBasisRead.portAnswer_first_decode,ReceiverBasisRead.portAnswer_challenge_decode,
    ReceiverBasisRead.portAnswer_bind_decode,Option.getD_some,ReceiverProgramming.source,
    ReceiverProgramming.release,ReceiverProgramming.pkt]

/-- A consumed write can be called again. Even when the caller uses the
new global table to assemble its request, both endpoints suppress this
reply and preserve the same state. -/
theorem program_eval_fixed [Nonempty P.Seed] (prog : Bool) (sid : Sid) (g : State P Sid)
    (D : ReceiverProgramming.Draw P Sid) (n : P.Salt) (dflt : P.Table) (K : P.Flight1)
    (reachable : g.tables = D.bank ∨ (g.registered sid).isSome) :
    ProbOracleComp.runWith (algebraic sid) (program prog {D.coins with η := n} D.h dflt K) g =
      PMF.pure (ReceiverHybridBridge.fire sid (ReceiverProgramming.source prog sid D n)
        (ReceiverProgramming.release prog sid D n) K g) := by
  rw [program_eval]
  rcases reachable with he | hd
  · dsimp only [ReceiverHybridBridge.fire,ReceiverProgramming.source,ReceiverProgramming.release,
      ReceiverProgramming.pkt]
    rw [he]
  · simp only [ReceiverHybridBridge.fire,installFresh_duplicate _ _ _ hd,
      ReceiverProgramming.release,Bool.false_eq_true,ite_false]

/-- Separate accounting for global evaluations and trusted installs. -/
def charge (write : Bool) : ℕ ⊕ Action P → ℕ
  | .inl _ => 0
  | .inr (.inl _) => if write then 0 else 1
  | .inr (.inr _) => if write then 1 else 0

private theorem cells_cost (write : Bool) (xs : List P.Addr) (dflt : P.Table) :
    OracleComp.IsCostBounded (charge write) (cells xs dflt) (if write then 0 else xs.length) := by
  induction xs generalizing dflt with
  | nil => cases write <;> exact .pure _ _
  | cons x xs ih =>
    unfold cells
    have h : OracleComp.IsCostBounded (charge write) (get .main (code P.Addr x))
        (if write then 0 else 1) := OracleComp.IsCostBounded.query _
    cases write <;> apply (h.bind (fun y => ih (Function.update dflt x
      ((Function.partialInv (mainEnc P x) y).getD (dflt x))))).mono <;> simp [Nat.add_comm]

private theorem value_cost {α : Type} (dflt : P.Table) (A : Finset P.Addr)
    (B : P.Table → Finset P.Addr) (f : P.Table → α) (u v : ℕ)
    (h₁ : A.card ≤ u) (h₂ : ∀ T, (B T).card ≤ v) (write : Bool) :
    OracleComp.IsCostBounded (charge write) (readValue dflt A B f) (if write then 0 else u + v) := by
  unfold readValue
  have fst := cells_cost write (readOrder A) dflt
  cases write
  · refine ((fst.bind (m := v) (fun t => ((cells_cost false (readOrder (B t)) t).bind
        (m := 0) fun _ => .pure _ 0).mono (by simpa [readOrder_length] using h₂ t)))).mono ?_
    simpa [readOrder_length] using Nat.add_le_add_right h₁ v
  · exact fst.bind (m := 0) fun t => (cells_cost true (readOrder (B t)) t).bind (m := 0) fun _ => .pure _ _

private theorem get_cost (write : Bool) (j : HashPort) (x : Word (j.inputBits P)) :
    OracleComp.IsCostBounded (charge write) (get j x) (if write then 0 else 1) :=
  OracleComp.IsCostBounded.query _

/-- Physical action budget on either path. The old-digest path has one
additional public read. Both modes make a single trusted install request. -/
theorem program_cost [Nonempty P.Seed] (write prog : Bool) (c : SendCoins P) (h : BitVec P.wb)
    (dflt : P.Table) (K : P.Flight1) :
    OracleComp.IsCostBounded (charge write) (program prog c h dflt K)
      (if write then 1 else 5 * Fintype.card P.Row + 2 * Fintype.card P.Check + 5 + (if prog then 0 else 1)) := by
  have pk := value_cost dflt (packetReads K) (packetReads₂ K) (fun T => Sender.packet T c K)
    _ _ (packetReads_card_le K) (packetReads₂_card_le K) write
  have tags (ρ : P.Seed) := value_cost dflt (tagReads ρ) (tagReads₂ c ρ)
    (fun T => (Sender.tags T c ρ,Sender.delta T c ρ)) 2 (2 * Fintype.card P.Check)
    ((Finset.card_insert_le _ _).trans (by simp))
    (fun T => by unfold tagReads₂; exact Finset.card_image_le.trans (by simp [Nat.mul_comm])) write
  have hd (p : P.Packet) : OracleComp.IsCostBounded (charge write)
      (digestFor prog h p) (if prog then 0 else (if write then 0 else 1)) := by
    cases prog with
    | true => exact .pure _ _
    | false => exact ((get_cost write .bind _).bind (m := 0) fun _ => .pure _ 0).mono (by simp)
  have fst : OracleComp.IsCostBounded (charge write) (first K) (if write then 0 else 1) :=
    ((get_cost write .first _).bind (m := 0) fun _ => .pure _ 0).mono (by simp)
  have ins (req : ReceiverWrite.RequestWrite P) : OracleComp.IsCostBounded (charge write)
      (ProbOracleComp.query (spec := ActionSpec P) (.inr req)) (if write then 1 else 0) :=
    OracleComp.IsCostBounded.query _
  unfold program
  refine (pk.bind (fun p => (hd p).bind (fun digest => fst.bind (fun d =>
    (get_cost write .challenge (code (FS.Digests P) (d,digest))).bind (fun y =>
      (tags ((decode P.Seed y).getD (Classical.choice ‹Nonempty P.Seed›))).bind (fun td =>
        (ins (p,digest)).bind (m := 0) (fun ok => .pure (if ok then some ((p,td.1),td.2) else none) 0))))))).mono ?_
  cases write <;> cases prog <;> simp <;> omega

omit [DecidableEq Sid] in
/-- The same bound expressed on the *executed* public XOR calls and trusted
backdoor requests. Loading, measuring and clearing scratch are device work. -/
theorem physical_cost [Session Sid] [Nonempty P.Seed] (sid : Sid)
    (kind : ReceiverRuntimeCosts.Charge) (prog : Bool) (c : SendCoins P) (h : BitVec P.wb)
    (dflt : P.Table) (K : P.Flight1) :
    let write := match kind with | .eval => false | .install => true
    OracleComp.IsCostBounded (ReceiverRuntimeCosts.cost kind)
      (ProbOracleComp.simulate (physical sid) (program prog c h dflt K))
      (if write then 1 else 5 * Fintype.card P.Row + 2 * Fintype.card P.Check + 5 + (if prog then 0 else 1)) := by
  intro write
  apply ProbOracleComp.isCostBounded_simulate (cost := fun q => charge write (.inr q))
    (cost' := ReceiverRuntimeCosts.callCost kind)
  · rintro (⟨j,x⟩ | req)
    · cases kind <;> exact ReceiverRuntimeCosts.readNative_cost _ sid j x
    · unfold physical ReceiverRuntime.install ReceiverRuntime.callNet
      cases kind <;> exact (OracleComp.IsCostBounded.query _).bind (m := 0) (fun _ => .pure _ 0)
  · exact (program_cost write prog c h dflt K).of_le fun q => by cases q <;> rfl

end EchoOT.BatchOT.Global.ReceiverHonestProgram
