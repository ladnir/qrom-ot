import QromOT.Efficiency.Simulator.Explicit.MainWord
import QromOT.Efficiency.Execution.PartyUniformCodec

/-! # The explicit challenge fallback is normalized by a uniform finite field validator -/

noncomputable section
set_option backward.isDefEq.respectTransparency false
namespace QromOT.BatchOT.Global.SimQPTExplicit

open Cslib Cslib.Probability Cslib.Crypto.Protocols.UC Cslib.Crypto.Protocols.UC.Quantum
open QromOT.BatchOTq Compact SessionRouting SimQPT CertifiedNetworkPorts CertifiedPartyUniform
open Turing.MultiTapeTM ComputableInPolyTime

theorem readWord_ofFn {X : Type} (c : BitCode X) (fallback : X) (v : Fin c.width → Bool) :
    readWord c fallback (List.ofFn v) = (c.dec v).getD fallback := by
  have hl : (List.ofFn v).length = c.width := List.length_ofFn
  have h : (fun i : Fin c.width => (List.ofFn v)[Fin.cast hl.symm i]) = v := by
    funext i
    simp
  simp only [readWord,hl,dite_true,h]

section Native

variable {P : Params} {Sid : Type} [Session Sid] (d : Defaults P) (sid : Sid)
    (w : WordInterface (SimImport P Sid))
    {card : SimQuery P Sid → ℕ} (lend : ∀ j, SimLending P Sid j ≃ Fin (card j))
    (pos : WirePos (ReceiverRuntime.W P Sid)) (limit : ℕ)

theorem explicit_seed_word (dig : FS.Digests P) :
    word P.seedCode <$> lowerRuntime sid w lend pos limit (readChallenge d sid dig) =
    (fun b => word P.seedCode (readWord P.seedCode d.seed b)) <$>
      (List.ofFn <$> lowerRuntime sid w lend pos limit
        (ReceiverRuntime.readNative sid .challenge (code (FS.Digests P) dig))) := by
  unfold readChallenge
  simp only [bind_pure_comp,lowerRuntime_map,Functor.map_map]
  exact congrArg (fun f => f <$> lowerRuntime sid w lend pos limit
    (ReceiverRuntime.readNative sid .challenge (code (FS.Digests P) dig))) (funext fun x => by
      rw [readWord_ofFn]
      rfl)

end Native

variable {X Op : Type} [Finite Op] [DecidableEq Op] {i : X ↪ List Bool}
    {F : ℕ → Params} (d : ∀ k, Defaults (F k)) {k : X → ℕ}
    {probe : X → FunctionOracleComp Op (List Bool)}

omit [Finite Op] in
theorem seed_after_read_ppt
    (hk : ComputableInPolyTime k i encUnary)
    (hv : HasValidation (fun j => (F j).seedCode))
    (hd : ComputableInPolyTime (fun j => word (F j).seedCode (d j).seed) encUnary encBits)
    (hp : IsOraclePPTOn i encBits probe) :
    IsOraclePPTOn i encBits (fun x =>
      (fun b => word (F (k x)).seedCode (readWord (F (k x)).seedCode (d (k x)).seed b)) <$> probe x) :=
  hp.map_with ((normalize_ppt (fun j => (F j).seedCode) (fun j => (d j).seed) hv hd).comp
    ((hk.comp (ComputableInPolyTime.fst i encBits)).prod (ComputableInPolyTime.snd i encBits)))

end QromOT.BatchOT.Global.SimQPTExplicit
