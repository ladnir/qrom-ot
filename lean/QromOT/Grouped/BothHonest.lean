import QromOT.Grouped.PublicEndpoints
/-! # Both honest parties, including the live authenticated global setup -/
noncomputable section
namespace QromOT.BatchOT.Grouped.Shape.Encoding
open Cslib Cslib.Quantum Cslib.Crypto.Protocols.UC Cslib.Crypto.Protocols.UC.Quantum
open Cslib.Crypto.Protocols.UC.Quantum.ProgrammableRO (State)
open QromOT.BatchOTq
set_option synthInstance.maxSize 2400
set_option maxHeartbeats 900000
variable {P : Params} {S : Shape P}

open QromOT.BatchOT.Global.AuthenticatedAbsorb
open FS General.Realization.AsymFS
open scoped Classical
variable {Sid W Ref : Type} [DecidableEq Sid] [Wires W] [Fintype Ref] [DecidableEq Ref]
    [Fintype Sid] [∀ x, Nonempty (S.Value x)] [Nonempty P.OutSeed] [Nonempty S.D]
    [Nonempty {δ : P.L // P.π δ = 1}] [Nonempty P.Salt] [Nonempty P.OutSalt]
    [Nonempty P.Offset] [Nonempty S.codec.Random] [LocalCodec S.codec] [Disclosure S.codec]
    [Nonempty P.RowPub]
    (E : S.Encoding Sid) (sid : Sid) (enc : ProbComp P.EncCoins) (key : ProbComp P.KeyCoins)
    (H : Receiver.Rows.RowHiding P) (hs : Transcript.SeedLaw S) (law : enc.eval = P.encLaw)
    (both : Passive.BothTails P H) (hp : ∀ v : P.Pad, v + v = 0)
    {d : ℕ} (M : OutputSpec P d)

open PublicRun
local notation "𝒰" => Cslib.Probability.PMF.uniformOfFintype

/-- The test samples the ambient oracle and both tapes internally. -/
def honestView (Y : E.CallerProgram W Bool) (ρ : Device W Ref) (fake : Bool) :
    Switch.View S :=
  Switch.mix (𝒰 (Base S Sid)) fun B => Switch.mix (S.senderCoins enc).eval fun s =>
    Switch.mix (S.receiverCoins key).eval fun r =>
      Switch.initial r (S.bits.symm 0) fun T k _ =>
        observeBook sid E Y ρ B s r.choice r.matrix fake T k

def honestFee (Y : E.CallerProgram W Bool) (ρ : Device W Ref) (fake : Bool) :=
  Switch.advantage key (Switch.test key (E.honestView sid enc key Y ρ fake) ∅ (S.bits.symm 0))

def honestError (Y : E.CallerProgram W Bool) (ρ : Device W Ref) (Q : ℕ) :=
  (decodingError enc key S + E.honestFee sid enc key Y ρ false) +
  (publicCost H S Q + (decodingError enc key S + E.honestFee sid enc key Y ρ true))

omit [LocalCodec S.codec] [Disclosure S.codec] in
include hp in
theorem passive_pooled (Y : E.CallerProgram W Bool) (ρ : Device W Ref) (fake : Bool) :
    |((𝒰 (Base S Sid)).bind (fun B => batch enc key (readBook sid E Y ρ B fake)) true).toReal -
      average (𝒰 (Base S Sid)) (fun B => uniformScore sid E Y ρ B enc key fake)| =
      E.honestFee sid enc key Y ρ fake := by
  unfold honestFee
  rw [← Switch.honest_switch key _ _ (by
    exact Switch.blind_mix _ _ fun B => Switch.blind_mix _ _ fun s =>
      Switch.blind_mix _ _ fun r => fun _ _ _ _ => rfl)]
  simp only [Switch.gap,honestView,Switch.hybrid_mix,Switch.initial_law key _ _ _ hp,
    Switch.none_law,batch_original,experiment,uniformScore,Transcript.mean,
    Cslib.Probability.PMF.bind_apply_toReal,average]

include hs law both hp M in
theorem honest_bound (Y : E.CallerProgram W Bool) (ρ : Device W Ref)
    (ok : E.allowed sid ∅ Y) {Q : ℕ} (hq : OracleComp.IsCostBounded (E.count W) Y Q) :
    |(E.realGame sid enc key ∅ Y ρ true).toReal -
      (E.idealGame sid enc key ∅ Y ρ true).toReal| ≤ E.honestError sid enc key H Y ρ Q := by
  let a : Hidden.Odd P := Classical.ofNonempty
  have : Nonempty (PadSwap.Shift P.L) :=
    ⟨a.val,fun h => by have he := a.property; rw [h,map_zero] at he; exact zero_ne_one he⟩
  rw [setup_real,setup_ideal]
  have gap (fake : Bool) :
      |((𝒰 (Base S Sid)).bind (fun B => batch enc key (endpoint sid E Y ρ B fake)) true).toReal -
        average (𝒰 (Base S Sid)) (fun B => uniformScore sid E Y ρ B enc key fake)| ≤
        decodingError enc key S + E.honestFee sid enc key Y ρ fake := by
    rw [← passive_pooled E sid enc key hp Y ρ fake]
    refine (abs_sub_le _ _ _).trans (add_le_add ?_ le_rfl)
    have h := bind_gap (𝒰 (Base S Sid)) _ _ _ (fun B =>
      PublicRun.decoded sid E Y ρ B enc key fake ok)
    rwa [average_const] at h
  refine (abs_sub_le _ _ _).trans (add_le_add (gap false) ?_)
  refine (abs_sub_le _ _ _).trans (add_le_add ?_ ((abs_sub_comm ..).le.trans (gap true)))
  rw [average_uniform,average_uniform]
  exact Transcript.avg_le fun B => uniform_loss sid E Y ρ B enc key M H hs law both hq

include hs law both hp M in
theorem both_honest {AQ AR : Type} {LA : ℕ → AQ → Type}
    (A : E.RealAdv sid AQ AR LA) (Z : E.Caller sid ∅ AQ AR LA)
    (n : ℕ) (z : List Bool) {Q : ℕ}
    (hq : OracleComp.IsCostBounded (E.count _) (Global.AuthenticatedAbsorb.joint A ∅ Z n z) Q) :
    let ctx := Global.AuthenticatedAbsorb.joint A ∅ Z
    |(Quantum.GlobalPort.exec E.setup (E.real sid enc key) A ∅ Z n z true).toReal -
      (Quantum.GlobalPort.exec E.setup (E.ideal sid) (E.simulator sid enc key A) ∅ Z n z true).toReal| ≤
      E.honestError sid enc key H (ctx n z) (ctx.init n z) Q := by
  dsimp only
  rw [real_exact,ideal_exact _ _ _ _ _ _ _ _ _ (by decide)]
  exact honest_bound E sid enc key H hs law both hp M _ _ (joint_allowed E sid ∅ A Z n z) hq

end QromOT.BatchOT.Grouped.Shape.Encoding
