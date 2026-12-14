import QromOT.Efficiency.Sampling.HonestClean
import QromOT.Efficiency.Sampling.Controller

/-! # Passive machine on the encoded bank and a single key vector -/

noncomputable section
namespace QromOT.BatchOT.Global.CertifiedFixed
open Cslib Cslib.Quantum Cslib.Crypto.Protocols.UC Cslib.Crypto.Protocols.UC.Quantum
open QromOT.BatchOTq QromOT.BatchOT.FS QromOT.BatchOTq.Receiver.Rows QromOT.BatchOT.FS.Domains
open AuthenticatedLayout AuthReceiverReplay SessionRouting CertifiedHash

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1200000

section Congr
variable {P : Params} {Sid : Type} [Session Sid] [DecidableEq Sid]

omit [DecidableEq Sid] in
private theorem delta_eq {f g : Sid → FixedTables.Tables P} {i : Sid}
    (h : f i = g i) (batch : ProgrammableRO.Writes (Value (P := P))) :
    deltaBatch (Programmable.answer (GlobalLayout.layout P Sid) {tables := f}) i batch =
      deltaBatch (Programmable.answer (GlobalLayout.layout P Sid) {tables := g}) i batch := by
  unfold deltaBatch
  apply List.map_congr_left
  rintro ⟨x,v⟩ _
  have ha : Programmable.answer (GlobalLayout.layout P Sid) {tables := f} (encodeAddress i x) =
      Programmable.answer (GlobalLayout.layout P Sid) {tables := g} (encodeAddress i x) := by
    rw [← answer_native,← answer_native]
    simp only [Quantum.ProgrammableRO.State.answer,CompressedOracle.typedTableAnswer,
      decodeAddress_encode,Quantum.ProgrammableRO.State.lookup,ProgrammableRO.empty,Option.getD_none]
    rcases x with ⟨p,x⟩
    cases p <;> simp only [readTables,h]
  exact congrArg (fun old => (encodeAddress i x,old + encodeAnswer (Sid := Sid) x v)) ha

variable [Nonempty P.Table] [Nonempty P.Seed] [Nonempty P.OutSeed]
  [Nonempty {Δ : P.L // P.π Δ = 1}] [Nonempty P.Salt] [Nonempty P.Offset] [Nonempty P.OutSalt]

theorem honestClean_foreign (H : RowHiding P) (sid : Sid)
    (encS : ProbComp P.EncCoins) (keyS : ProbComp P.KeyCoins)
    (base : FixedTables.Tables P) {f g : Sid → FixedTables.Tables P}
    (h : ∀ j, j ≠ sid → f j = g j)
    (ch : CorruptSender.Lattice.Challenge P) (κ : ℕ) (D : HonestPlan P Sid) (b : ℕ) :
    honestClean H sid encS keyS base f ch κ D b =
      honestClean H sid encS keyS base g ch κ D b := by
  unfold honestClean
  congr 1
  funext q
  rcases q with q | ⟨o,_ | ws⟩
  · rcases q with ⟨_,_⟩ | _ | _ <;> rfl
  · rfl
  rcases o with _ | _ | ⟨i,_ | _⟩ <;> try rfl
  funext ⟨st,front,c⟩
  by_cases hi : i = sid
  · simp only [ite_eq_left hi]
  cases ws with
  | nil => simp only [ite_eq_right hi]
  | cons x xs => simp only [ite_eq_right hi,delta_eq (h i hi)]

end Congr

variable {X : Type} {F : X → Params} {S : X → Type} [∀ p, Session (S p)] [∀ p, DecidableEq (S p)]
  {b : X → ℕ} {code : ∀ p, S p ↪ BitString (b p)} {C : ∀ p, Codecs (F p)} {sid : ∀ p, S p}
  {enc : X ↪ List Bool} (D : DoubleCircuit enc code C sid)

def deckHonest (p : X) [Nonempty (F p).Table] [Nonempty (F p).Seed] [Nonempty (F p).OutSeed]
    [Nonempty {Δ : (F p).L // (F p).π Δ = 1}] [Nonempty (F p).Salt] [Nonempty (F p).Offset]
    [Nonempty (F p).OutSalt] (H : RowHiding (F p))
    (encS : ProbComp (F p).EncCoins) (keyS : ProbComp (F p).KeyCoins)
    (κ scratch : ℕ) (h : Header (F p)) :=
  let ts := unpack (CertifiedHash.lookup code C sid p h.1)
  honestClean H (sid p) encS keyS (ts (sid p)) ts h.2 κ (honestPlan D p h.1) scratch

end QromOT.BatchOT.Global.CertifiedFixed
