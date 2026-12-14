import QromOT.Efficiency.Reduction.Sender
import QromOT.Efficiency.Oracle.Hash.Budget
import QromOT.Efficiency.Oracle.Hash.NativeBank

set_option backward.isDefEq.respectTransparency false
namespace QromOT.BatchOT.Global.CertifiedFixed
open Cslib Cslib.Quantum Cslib.Crypto Cslib.Crypto.Protocols.UC Cslib.Crypto.Protocols.UC.Quantum
open QromOT.BatchOT.FS QromOT.BatchOT.FS.Domains QromOT.BatchOT.FS.Seeded
open QromOT.BatchOTq CertifiedHash
open Cslib.Probability.PMF (uniformOfFintype uniformOfFintype_prod uniformOfFintype_map_equiv)
open AuthReceiverReplayCaller (ScopedCaller)

variable {P : Params} [Nonempty P.Table] [Nonempty P.Seed] [Nonempty P.OutSeed]
variable {Sid : Type} {s : ℕ}

def senderDegrees (B Q : ℕ) : Bool → ℕ
  | false => 2 * B
  | true => 2 * Q

abbrev SenderTape (sid : Sid ↪ BitString s) (C : Codecs P) (B Q : ℕ) :=
  BitString (bankRandomBits sid C (senderDegrees B Q))

abbrev TargetSeedState (h : Seeded.Hashes P) (k : Dom4 → ℕ) :=
  ((∀ i : Dom, (h.main i).Seed (k .main)) × (Fin (k .packet) → h.F)) ×
    (h.first.Seed (k .first) × h.challenge.Seed (k .challenge))

noncomputable def senderSeedEquiv (sid : Sid ↪ BitString s) (C : Codecs P)
    (B Q : ℕ) :
    DomainSeed sid C (senderDegrees B Q) ≃
      TargetSeedState (target C) (fun _ => 2 * B) × ForeignSeed.Seed (foreign sid C) (2 * Q) where
  toFun seeds :=
    (((fun d _ => seeds (false, .inl d), seeds (false, .inr none)),
      (fun _ => seeds (false, .inr (some false)), fun _ => seeds (false, .inr (some true)))),
      foreignSeedOf sid C seeds)
  invFun p d := match d with
    | (false, .inl i) => p.1.1.1 i ()
    | (false, .inr none) => p.1.1.2
    | (false, .inr (some false)) => p.1.2.1 ()
    | (false, .inr (some true)) => p.1.2.2 ()
    | (true, i) => p.2 i ()
  left_inv seeds := by
    funext d
    rcases d with ⟨_ | _, d | (_ | (_ | _))⟩ <;> rfl
  right_inv p := by
    obtain ⟨⟨⟨m, b⟩, f, c⟩, t⟩ := p
    have hm : (fun i (_ : Unit) => m i ()) = m := by
      funext _ u; cases u; rfl
    have hf : (fun _ : Unit => f ()) = f := by funext u; cases u; rfl
    have hc : (fun _ : Unit => c ()) = c := by funext u; cases u; rfl
    have ht : (fun i (_ : Unit) => t i ()) = t := by
      funext _ u; cases u; rfl
    exact Prod.ext (Prod.ext (Prod.ext hm rfl) (Prod.ext hf hc)) ht

private theorem pairUniform {V W : Type} [Fintype V] [Nonempty V] [Fintype W] [Nonempty W] :
    (uniformOfFintype W).bind (fun b => (uniformOfFintype V).bind fun a => PMF.pure (a, b)) =
      uniformOfFintype (V × W) := by
  rw [PMF.bind_comm]
  exact uniformOfFintype_prod V W

omit [Nonempty P.OutSeed] in
theorem targetInitUniform (h : Seeded.Hashes P) (k : Dom4 → ℕ) :
    (seededFour h k).init.eval = uniformOfFintype (TargetSeedState h k) := by
  have hb : (sBind h (k .packet)).init.eval = uniformOfFintype (Fin (k .packet) → h.F) :=
    ProbComp.eval_uniform (Fin (k .packet) → h.F)
  have hl : (QMachine.Parallel.pair (sMain h (k .main)) (sBind h (k .packet))).init.eval =
      uniformOfFintype ((∀ i : Dom, (h.main i).Seed (k .main)) × (Fin (k .packet) → h.F)) := by
    simp only [QMachine.Parallel.pair, hb, ProbComp.eval_bind, ProbComp.eval_pure,
      ProbComp.eval_uniform]
    exact pairUniform (V := ∀ i : Dom, (h.main i).Seed (k .main)) (W := Fin (k .packet) → h.F)
  have hr : (QMachine.Parallel.pair (sFirst h (k .first)) (sChal h (k .challenge))).init.eval =
      uniformOfFintype (h.first.Seed (k .first) × h.challenge.Seed (k .challenge)) := by
    simp only [QMachine.Parallel.pair, ProbComp.eval_bind, ProbComp.eval_pure, ProbComp.eval_uniform]
    exact pairUniform (V := h.first.Seed (k .first)) (W := h.challenge.Seed (k .challenge))
  change (do
    let right ← (QMachine.Parallel.pair (sFirst h (k .first)) (sChal h (k .challenge))).init
    let left ← (QMachine.Parallel.pair (sMain h (k .main)) (sBind h (k .packet))).init
    pure (left, right)).eval = _
  rw [ProbComp.eval_bind, hr]
  simp only [ProbComp.eval_bind, hl, ProbComp.eval_pure]
  exact pairUniform
    (V := (∀ i : Dom, (h.main i).Seed (k .main)) × (Fin (k .packet) → h.F))
    (W := h.first.Seed (k .first) × h.challenge.Seed (k .challenge))

noncomputable def senderTapeEquiv (sid : Sid ↪ BitString s) (C : Codecs P) (B Q : ℕ) :=
  (bankSeedTape sid C (senderDegrees B Q)).trans (senderSeedEquiv sid C B Q)

variable [Session Sid] [DecidableEq Sid] [Nonempty P.RowPub]
  {AQ AR : Type} {LA : ℕ → AQ → Type}

/-- A vector-input sender test whose only fixed table advice is one binary tape. -/
noncomputable def senderTapeTest (sidCode : Sid ↪ BitString s) (C : Codecs P)
    (sid : Sid) (keyS : ProbComp P.KeyCoins) (B Q : ℕ) (t : SenderTape sidCode C B Q)
    (A : AuthenticatedReceiver.RealAdv P sid AQ AR LA) (Z : ScopedCaller P sid {0} AQ AR LA) :=
  let seeds := senderTapeEquiv sidCode C B Q t
  senderTest sid keyS (target C) (foreign sidCode C) B Q seeds.1 seeds.2 A Z

theorem sender_readOnly_tape (sidCode : Sid ↪ BitString s) (C : Codecs P)
    (sid : Sid) (keyS : ProbComp P.KeyCoins) (B Q : ℕ)
    (A : AuthenticatedReceiver.RealAdv P sid AQ AR LA) (Z : ScopedCaller P sid {0} AQ AR LA)
    (k : ℕ) (z : List Bool) (ch : CorruptSender.Lattice.Challenge P) :
    readOnlyTest (CertifiedSender.seededTest sid keyS (target C) (foreign sidCode C) B Q A Z) k z ch =
      (uniformOfFintype (SenderTape sidCode C B Q)).bind fun t =>
        readOnlyTest (senderTapeTest sidCode C sid keyS B Q t A Z) k z ch := by
  rw [sender_readOnly_mixture, targetInitUniform, ProbComp.eval_uniform]
  let f := fun p : TargetSeedState (target C) (fun _ => 2 * B) ×
      ForeignSeed.Seed (foreign sidCode C) (2 * Q) =>
    readOnlyTest (senderTest sid keyS (target C) (foreign sidCode C) B Q p.1 p.2 A Z) k z ch
  change _ = (uniformOfFintype _).bind (f ∘ senderTapeEquiv sidCode C B Q)
  rw [← PMF.bind_map, uniformOfFintype_map_equiv]
  have hp := uniformOfFintype_prod (TargetSeedState (target C) (fun _ => 2 * B))
    (ForeignSeed.Seed (foreign sidCode C) (2 * Q))
  symm
  rw [← hp, PMF.bind_bind]
  apply congrArg (PMF.bind _)
  funext a
  rw [PMF.bind_map]
  rfl

end QromOT.BatchOT.Global.CertifiedFixed
