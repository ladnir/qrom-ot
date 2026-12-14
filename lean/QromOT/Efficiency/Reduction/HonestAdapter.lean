import QromOT.Efficiency.Reduction.HonestCore
import QromOT.Efficiency.Reduction.HonestFuse

namespace QromOT.BatchOT.Global.CertifiedFixed
open Cslib Cslib.Quantum Cslib.Crypto Cslib.Crypto.Protocols.UC Cslib.Crypto.Protocols.UC.Quantum
open Cslib.Crypto.Protocols.UC.Quantum.QMachine.Parallel RoutedOracle
open QromOT.BatchOTq QromOT.BatchOTq.Compact QromOT.BatchOT.FS QromOT.BatchOT.FS.Seeded
open QromOT.BatchOTq.Receiver.Rows CertifiedHash
open AuthReceiverReplayCaller (environment)

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 3500000

variable {P : Params} {Sid : Type} [Session Sid] [DecidableEq Sid]
  [Nonempty P.Table] [Nonempty P.Seed] [Nonempty P.OutSeed] [Nonempty P.RowPub]
  [Nonempty {Δ : P.L // P.π Δ = 1}] [Nonempty P.Salt] [Nonempty P.Offset] [Nonempty P.OutSalt]
  {s : ℕ} {AQ AR : Type} {LA : ℕ → AQ → Type}

noncomputable def honestAdapterMachine (encS : ProbComp P.EncCoins) (keyS : ProbComp P.KeyCoins)
    (H : RowHiding P) (t : FixedTables.Tables P) (ch : CorruptSender.Lattice.Challenge P) (κ : ℕ) :=
  ((frozen PassiveExchange.adapter (.fresh ⟨t.first,t.challenge⟩)).liftRight (LP P)
    (partySpec 2 (BatchInput P) (OTOutput P.Output))).comp (fixedGroupedCore encS keyS H t ch κ)

/-- Execute the original honest fixed-tape test through the checked passive
adapter backed by the selected mathematical table and constant challenge.
This retains the foreign seeded caller and all adaptive writes. -/
theorem honestTape_adapter_run (sidCode : Sid ↪ BitString s) (C : Codecs P)
    (sid : Sid) (encS : ProbComp P.EncCoins) (keyS : ProbComp P.KeyCoins)
    (H : RowHiding P) (budget : ℕ → ℕ)
    (t : ∀ k, HonestTape sidCode C (honestDegrees P budget k) (budget k))
    (A : AuthenticatedReceiver.RealAdv P sid AQ AR LA)
    (Z : AuthHonestLocal.Env (P := P) (AQ := AQ) (AR := AR) (LA := LA) sid ∅)
    (κ : ℕ) (z : List Bool) (ch : CorruptSender.Lattice.Challenge P) :
    let c := honestDegrees P budget κ
    let seeds := honestTapeEquiv sidCode C c (budget κ) (t κ)
    let E := environment sid ∅ A Z
    let ρ := ReceiverWide.prepare (P := P) (E.init κ z)
    readOnlyTest (honestTapeTest sidCode C sid encS keyS H budget t A Z) κ z ch =
      (honestAdapterMachine encS keyS H (honestFixedTables (target C) c seeds.1) ch κ).run
        (fixedCaller sid (foreign sidCode C) (budget κ) seeds.2 (E κ z)) ρ := by
  intro c seeds E ρ
  let F := fixedHonestReduction encS keyS H (target C) c seeds.1
  let K := readOnlyInput (ι := Sender.KeyQ) ch
  let prog := fixedCaller sid (foreign sidCode C) (budget κ) seeds.2 (E κ z)
  let T := honestFixedTables (target C) c seeds.1
  have h : readOnlyTest (honestTapeTest sidCode C sid encS keyS H budget t A Z) κ z ch =
      (F.comp K).run prog ρ := (QMachine.run_comp _ _ _ _).symm
  refine h.trans (fixedHonest_run_dense encS keyS H (target C) c seeds.1 ch prog ρ) |>.trans ?_
  refine (denseHonestFront_adapter T ((denseHonestCore encS keyS H T).comp K) prog ρ).trans ?_
  exact QMachine.RunEq.comp (denseHonestCore_grouped encS keyS H T ch κ)
    ((frozen PassiveExchange.adapter (.fresh ⟨T.first,T.challenge⟩)).liftRight (LP P)
      (partySpec 2 (BatchInput P) (OTOutput P.Output))) prog ρ

end QromOT.BatchOT.Global.CertifiedFixed
