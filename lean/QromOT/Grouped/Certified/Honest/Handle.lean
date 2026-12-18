import QromOT.Grouped.Certified.Honest.HandleAux.Net

/-! # X2h: the `handle` field of the honest certificate

`honest_handle` is the `handle` hypothesis of `honest_cert_fit` (`audit/a3/FitHonest.lean`;
its `honestOwn` is `fun _ => Fin.valEmbedding`): one lowered word activation of the elementary
real family is uniform strict oracle PPT.

Arguments (`FOUR-WAY-PLAN3.md` §4.2, rule "unlanded results are arguments"):

* `F : HonestFetcher Sid` with `hF : F.typed = honestTyped sid` (X2r supplies `honestFetch`);
* `N : NetCompiled F`, the X1n program `Compiled.network` at the fetcher
  `F.comap callEnc netIndex netIndex_ppt` (whose `Orders` come from `F.Orders` by
  `Fetcher.Orders.comap`), with `κ := fun x => x.1.secParam` (`call_k`),
  `C := fun x => x.1.corrupted` (`call_C`), `q := netSched` (`netSched_ppt`),
  `st := netMem` (`netMem_ppt`).

Proof, as the binary `HonestQPTFamily.wordStep_ppt`: `finite_cases` on the channel. The party
channel is the X2p word step on normalized words (`party_exact`, `partyBranch_ppt`); the network
channel is `N` with its output split (`net_exact` by `honest_lower`, `netBranch_ppt`).
-/
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1600000
set_option synthInstance.maxSize 4096
namespace QromOT.BatchOT.Grouped.Lattice.FourWay
open Cslib Cslib.Quantum Cslib.Crypto Cslib.Probability Cslib.Crypto.Protocols.UC
open Cslib.Crypto.Protocols.UC.Quantum Cslib.Crypto.Protocols.UC.Quantum.Computational
open QromOT.BatchOTq QromOT.BatchOT.Grouped.Shape QromOT.BatchOT.Grouped.Shape.Encoding
open FS.Growing FS.Growing.Regev Certified
open Turing.MultiTapeTM DepWordInterface
open HonestHandle
open scoped Classical

variable {Sid : Type} [Global.Session Sid] [DecidableEq Sid] (sid : Sid)
variable {AQ AR : ℕ → Type} {LA : (k : ℕ) → ℕ → AQ k → Type}
  (external : Presentation (fun k => LA k k) (fun k => netSpec (AQ k) (AR k)))

/-- **X2h** (`handle`): the lowered word activation of the honest certificate is uniform strict
oracle PPT, for every coherent fetcher `F` and every compiled network activation `N` over it. -/
theorem honest_handle (F : HonestFetcher Sid) (hF : F.typed = honestTyped sid)
    (N : NetCompiled F) :
    IsOraclePPTOn
      (encHandlerCall (encPPTParam 2) (encFinite (partyPort.words.sum rawReal.words).Channel) encBits)
      (encProd encBits encBits)
      (fun x => qWordHandleDep (fun k C => Quantum.GlobalPort.bindTarget
          ((realL encoding sid setupPort (LA := LA) external partyPort).protocol k) k C)
        (setupPort (Sid := Sid)).words (partyPort.words.sum rawReal.words)
        (setupPort (Sid := Sid)).lend (DepWordInterface.lendSum partyPort.lend rawReal.lend)
        (fun _ => Fin.valEmbedding) (honestCodec encoding sid setupPort (LA := LA) external partyPort)
        x.1 x.2.1 x.2.2) := by
  have := F.finite
  let branch : HonestHandle.Channel → Call →
      FunctionOracleComp (DeviceOperation ⊕ (setupPort (Sid := Sid)).words.Channel)
        (List Bool × List Bool) := fun t x =>
    match t with
    | .inl c => partyBranch c (x.1, ((.inl c, x.2.1.2), x.2.2))
    | .inr c => netBranch N (x.1, ((.inr c, x.2.1.2), x.2.2))
  have prep (t : HonestHandle.Channel) :
      ComputableInPolyTime (fun x : Call => (x.1, ((t, x.2.1.2), x.2.2))) callEnc callEnc :=
    call_p.prod (((ComputableInPolyTime.const t).prod call_raw).prod call_state)
  have hbranch : ∀ t, IsOraclePPTOn callEnc (encProd encBits encBits) (branch t) := by
    rintro (c | c)
    · exact (partyBranch_ppt c).preprocess (prep (.inl c))
    · exact (netBranch_ppt N).preprocess (prep (.inr c))
  refine (IsOraclePPTOn.finite_cases call_tag hbranch).of_eq ?_
  rintro ⟨p, ⟨t, w⟩, s⟩
  rcases t with c | c
  · exact (party_exact sid external c p w s).symm
  · exact (net_exact sid external F hF N c p w s).symm

end QromOT.BatchOT.Grouped.Lattice.FourWay
