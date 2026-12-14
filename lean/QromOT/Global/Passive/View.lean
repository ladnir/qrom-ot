import QromOT.Global.Receiver.HonestProgram
import QromOT.Security.OracleSimulation.PassiveState

/-! # Reading the passive simulator's transcript from the global oracle

The challenge is evaluated on the first-flight and packet digests. Both
digests are fixed without reading the challenge table. Consequently the
audited local simulator's initially conditioned table gives the same joint
law as using the canonical table, even for a continuation that sees the
entire table and private transcript.
-/
noncomputable section
namespace QromOT.BatchOT.Global.PassiveView
open Cslib Cslib.Quantum Cslib.Crypto.Protocols.UC Cslib.Crypto.Protocols.UC.Quantum
open QromOT.BatchOT QromOT.BatchOT.Passive QromOT.BatchOTq QromOT.BatchOTq.Passive
open Compact Receiver.Rows FixedTables Programmable SessionRouting ReceiverPhysicalTrigger ReceiverHonestProgram

variable {P : Params} {Sid : Type} [DecidableEq Sid] [Nonempty P.Seed]

def packet (H : RowHiding P) (c : PassiveCoins H) (T : P.Table) : P.Packet :=
  tailPacket H Finset.univ T c.sc (firstFlight c.n) (fun _ _ => 0) c.tl

def address (H : RowHiding P) (c : PassiveCoins H) (T : Tables P) : FS.Digests P :=
  (T.first (firstFlight c.n),T.bind (packet H c T.main))

def view (H : RowHiding P) (c : PassiveCoins H) (T : Tables P) (ρ : P.Seed) : Compact.PassiveView P :=
  ⟨firstFlight c.n,packet H c T.main,T.bind (packet H c T.main),ρ,passiveTags T.main c.sc.η ρ c.W,c.ab,c.sc.ζ⟩

/-- The public global implementation only reads the cells needed for each
part of the simulated transcript. The sampled local challenge coin is unused. -/
def readView (H : RowHiding P) (c : PassiveCoins H) (dflt : P.Table) : Code P (Compact.PassiveView P) := do
  let f := firstFlight c.n
  let l ← readValue dflt (packetReads f) (packetReads₂ f) (packet H c)
  let h ← binding l
  let k ← first f
  let y ← get .challenge (code (FS.Digests P) (k,h))
  let ρ := (decode P.Seed y).getD (Classical.choice ‹Nonempty P.Seed›)
  let tg ← readValue dflt (zeroTagReads c.sc.η ρ) (fun _ => ∅) (fun t => passiveTags t c.sc.η ρ c.W)
  return ⟨f,l,h,ρ,tg,c.ab,c.sc.ζ⟩

omit [Nonempty P.Seed] in
private theorem tag_congr (T U : P.Table) (c : PassiveCoins H) (ρ : P.Seed)
    (h : ∀ x ∈ zeroTagReads c.sc.η ρ, U x = T x) :
    passiveTags U c.sc.η ρ c.W = passiveTags T c.sc.η ρ c.W := by
  have hcv : U.checkExp ρ = T.checkExp ρ :=
    h _ (Finset.mem_union_left _ (Finset.mem_singleton_self _))
  have hbit : ∀ j : P.Check, U.bit c.sc.η ρ j 0 0 = T.bit c.sc.η ρ j 0 0 :=
    fun j => h _ (Finset.mem_union_right _ (Finset.mem_image_of_mem _ (Finset.mem_univ j)))
  simp only [passiveTags,hcv,hbit]

/-- Exact value of all returned fields, including the required shared-table
challenge and its dependent checksum bits. The entire oracle state is preserved. -/
theorem readView_eval (sid : Sid) (g : State P Sid) (H : RowHiding P)
    (c : PassiveCoins H) (dflt : P.Table) :
    ProbOracleComp.runWith (algebraic sid) (readView H c dflt) g =
      PMF.pure (view H c (g.tables sid) ((g.tables sid).challenge (address H c (g.tables sid))),g) := by
  let f := firstFlight c.n
  have hp := readValue_eval sid g dflt (packetReads f) (packetReads₂ f) (packet H c)
    (fun _ h₁ => packetReads₂_congr f h₁)
    (fun _ h₁ h₂ => tailPacket_congr _ _ _ _ _ _ h₁ h₂)
  have ht (ρ : P.Seed) := readValue_eval sid g dflt (zeroTagReads c.sc.η ρ) (fun _ => ∅)
    (fun T => passiveTags T c.sc.η ρ c.W) (fun _ _ => rfl) (fun t h _ => tag_congr _ t c ρ h)
  simp only [readView, f] at hp ⊢
  simp only [binding,first,ReceiverHonestProgram.get,ProbOracleComp.runWith_bind,
    ProbOracleComp.runWith_query,ProbOracleComp.runWith_pure,hp,ht,algebraic,PMF.pure_bind,
    ReceiverBasisRead.portAnswer_first_decode,ReceiverBasisRead.portAnswer_challenge_decode,
    ReceiverBasisRead.portAnswer_bind_decode,Option.getD_some,address,view]

/-- Conditional on every nonchallenge draw, replacing the private challenge
and the corresponding cell by a public read preserves their joint law for
all continuations. In particular, this does not charge prior public queries. -/
theorem challenge_law {α : Type} (H : RowHiding P) (c : PassiveCoins H)
    (T : Tables P) (next : (FS.Digests P → P.Seed) → Compact.PassiveView P → PMF α) :
    (Cslib.Probability.PMF.uniformOfFintype (FS.Digests P → P.Seed)).bind (fun B => next B (view H c T (B (address H c T)))) =
      (Cslib.Probability.PMF.uniformOfFintype (FS.Digests P → P.Seed)).bind fun B =>
        (Cslib.Probability.PMF.uniformOfFintype P.Seed).bind fun ρ =>
          next (Function.update B (address H c T) ρ) (view H c T ρ) :=
  Receiver.Bind.unif_point_resample (address H c T) (fun B ρ => next B (view H c T ρ))

end QromOT.BatchOT.Global.PassiveView
