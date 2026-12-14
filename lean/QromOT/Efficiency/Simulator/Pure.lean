import QromOT.Efficiency.Simulator.Certificate

/-! # Exact lowered words for the simulator's pure activation branches -/

noncomputable section
set_option backward.isDefEq.respectTransparency false
namespace QromOT.BatchOT.Global.SimQPT

open Cslib Cslib.Probability Cslib.Crypto.Protocols.UC Cslib.Crypto.Protocols.UC.Quantum
open Turing.MultiTapeTM DepWordInterface CertifiedPartyUniform
open QromOT.BatchOTq CertifiedNetworkPorts CertifiedNetworkCodecs CertifiedProfile
open HonestQPTState (TapeFields wordCodec wordCodec_width)

variable {Sid : Type} [Session Sid] [DecidableEq Sid] {F : ℕ → Params}
  [∀ k, Nonempty (F k).Table] [∀ k, Nonempty (F k).Seed] [∀ k, Nonempty (F k).OutSeed]
  [∀ k, Nonempty {Δ : (F k).L // (F k).π Δ = 1}]
  [∀ k, Nonempty (F k).Salt] [∀ k, Nonempty (F k).Offset] [∀ k, Nonempty (F k).OutSalt]
  (I : Instances F) (D : ∀ k, Fields (F k)) (sid : Sid)
  (T : ∀ k, TapeFields (F k)) (tail : ∀ k, BitCode (I.hide k).Tail)
  (draw : Samplers I sid) (fallback : ∀ k C, NativeState I sid k C)


variable {AQ AR : ℕ → Type} {LA : (k : ℕ) → ℕ → AQ k → Type}
  (external : Computational.Presentation (fun k => LA k k) (fun k => netSpec (AQ k) (AR k)))

theorem native_party (k : ℕ) (C : Finset (Fin 2)) (q : Fin 2 × BatchInput (F k))
    (s : (machine I sid draw k C).State) :
    (((machine I sid draw k C).handle (.inl q)).run s) = pure (.inl none,s) := by
  let B := CertifiedSimBudget.controller sid (I.enc k) (I.key k) (I.cfg k) (I.hide k)
  have hb (x : (B.machine k C).State) : (((B.machine k C).handle (.inl q)).run x) =
      pure (.inl none,x) := by
    revert x
    by_cases h₀ : C = ∅
    · rw [show B.machine k C = (AuthenticatedHonest.simulator sid (I.enc k) (I.hide k)).machine k C by
          simp [B,CertifiedSimBudget.controller,h₀]]
      intro x
      rfl
    by_cases hs : C = {0}
    · rw [show B.machine k C = (AuthSender.core sid (I.key k) (I.cfg k)).machine k C by
          simp [B,CertifiedSimBudget.controller,hs]]
      intro x
      rfl
    by_cases hr : C = {1}
    · rw [show B.machine k C = (AuthenticatedReceiver.core sid (I.enc k)).machine k C by
          simp [B,CertifiedSimBudget.controller,hr]]
      intro x
      rfl
    · rw [show B.machine k C = (AuthenticatedBoth.relay sid).machine k C by
          simp [B,CertifiedSimBudget.controller,h₀,hs,hr]]
      intro x
      rfl
  change ProbOracleComp.simulate _ (ProbOracleComp.simulate _ (((B.machine k C).handle (.inl q)).run s)) = _
  rw [hb, ProbOracleComp.simulate_pure, ProbOracleComp.simulate_pure]

theorem party_word (p : PPTParam 2) (req : (exported D external).Channel × List Bool) (s : List Bool)
    (q : Fin 2 × BatchInput (F p.secParam))
    (hq : (exported D external).decodeQuery p.secParam req.1 req.2 = .inl q) :
    Step I D sid T tail draw fallback external p req s =
      pure ((exported D external).reply p.secParam (.inl q) (.inl none),
        (codec I D sid T tail draw fallback p.secParam p.corrupted).enc
          ((codec I D sid T tail draw fallback p.secParam p.corrupted).decode s)) := by
  unfold Step qWordHandleDep qWordHandle
  dsimp only [DepWordInterface.atParam]
  generalize (exported D external).decodeQuery p.secParam req.1 req.2 = j at hq ⊢
  subst j
  erw [native_party,qLowerWith_pure,map_pure]
  rfl

abbrev full : Finset (Fin 2) := Finset.univ

def mailboxStep {P : Params} (q : AuthenticatedReceiver.Control P)
    (s : Option (FS.Message P) × Option (FS.Message P)) :
    AuthenticatedReceiver.Return P × (Option (FS.Message P) × Option (FS.Message P)) :=
  match q with
  | .inl _ => (.inl none,s)
  | .inr (.deliver _) => (.inr none,s)
  | .inr (.read i) => (.inr (if i = 0 then s.1 else s.2),s)
  | .inr (.inject i m) => (.inr none,if i = 0 then (some m,s.2) else (s.1,some m))

theorem fullState (k : ℕ) : (machine I sid draw k full).State =
    (Option (FS.Message (F k)) × Option (FS.Message (F k))) := by
  have h₀ : full ≠ ∅ := by decide
  have hs : full ≠ {0} := by decide
  have hr : full ≠ {1} := by decide
  exact (state_eq (F k) sid (I.enc k) (I.key k) (I.cfg k) (I.hide k) k full).trans
    (by simp only [StateAt,h₀,hs,hr,ite_false])

theorem native_full (k : ℕ) (q : AuthenticatedReceiver.Control (F k))
    (s : (machine I sid draw k full).State) :
    (((machine I sid draw k full).handle q).run s) =
      pure (Prod.map id (fun x => (fullState I sid draw k).symm ▸ x)
        (mailboxStep q ((fullState I sid draw k) ▸ s))) := by
  have h₀ : full ≠ ∅ := by decide
  have hs : full ≠ {0} := by decide
  have hr : full ≠ {1} := by decide
  have hb : (CertifiedSimBudget.controller sid (I.enc k) (I.key k) (I.cfg k) (I.hide k)).machine k full =
      (AuthenticatedBoth.relay sid).machine k full := by simp [CertifiedSimBudget.controller,h₀,hs,hr]
  let M := (CertifiedSimBudget.controller sid (I.enc k) (I.key k) (I.cfg k) (I.hide k)).machine k full
  have ht : ∀ x : M.State,
      ∃ e : M.State = (Option (FS.Message (F k)) × Option (FS.Message (F k))),
        ((M.handle q).run x) =
          pure (Prod.map id (fun y => e.symm ▸ y) (mailboxStep q (e ▸ x))) := by
    change M = _ at hb
    rw [hb]
    intro x
    refine ⟨rfl,?_⟩
    rcases q with q | (_ | _ | _) <;> rfl
  obtain ⟨e,he⟩ := ht s
  change ProbOracleComp.simulate _ (ProbOracleComp.simulate _ ((M.handle q).run s)) = _
  rw [he, ProbOracleComp.simulate_pure, ProbOracleComp.simulate_pure]

/-- The full-corruption controller is a deterministic pair of mailboxes.
This equality is against the actual lowered activation of the sampled family. -/
theorem full_word (p : PPTParam 2) (hp : p.corrupted = full)
    (req : (exported D external).Channel × List Bool) (s : List Bool) :
    Step I D sid T tail draw fallback external p req s =
      let k := p.secParam
      let q := (exported D external).decodeQuery k req.1 req.2
      let initial := (codec I D sid T tail draw fallback k p.corrupted).decode s
      let eq := congrArg (fun C => (machine I sid draw k C).State) hp
      let se := eq.trans (fullState I sid draw k)
      let result := mailboxStep q (se ▸ initial)
      pure ((exported D external).reply k q result.1,
        (codec I D sid T tail draw fallback k p.corrupted).enc (se.symm ▸ result.2)) := by
  obtain ⟨k,cap,C⟩ := p
  change C = full at hp
  subst C
  unfold Step qWordHandleDep qWordHandle
  dsimp only [DepWordInterface.atParam]
  erw [native_full,qLowerWith_pure,map_pure]
  rfl

end QromOT.BatchOT.Global.SimQPT
