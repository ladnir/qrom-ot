import EchoOT.BatchOT.Global.M6HonestQPTSeedProtocol
import EchoOT.BatchOT.Global.M6HonestQPTNormalizePPT
import EchoOT.BatchOT.Global.M6SetupWordsDeployment

/-! The actual dependent word activation of the resampled real endpoint. -/

noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2400000
namespace EchoOT.BatchOT.Global.M6HonestQPTFamily

open Cslib Cslib.Probability Cslib.Crypto.Protocols.UC Cslib.Crypto.Protocols.UC.Quantum
open Turing.MultiTapeTM DepWordInterface
open EchoOT.BatchOT EchoOT.BatchOTq M6NetworkPorts M6NetworkCodecs M6HonestQPTState M6PartyUniform

variable {F : ℕ → Params} {Sid : Type} [Session Sid]
  [∀ k, Nonempty (F k).Table] [∀ k, Nonempty (F k).Seed] [∀ k, Nonempty (F k).OutSeed]
  [∀ k, Nonempty {Δ : (F k).L // (F k).π Δ = 1}]
  [∀ k, Nonempty (F k).Salt] [∀ k, Nonempty (F k).Offset] [∀ k, Nonempty (F k).OutSalt]

structure Data (F : ℕ → Params) where
  enc : ∀ k, ProbComp (F k).EncCoins
  key : ∀ k, ProbComp (F k).KeyCoins
  seed : ∀ k, (F k).Seed
  table : ∀ k, (F k).Table
  sendDraw : ∀ k, ProbComp (SendCoins (F k))
  recvDraw : ∀ k, ProbComp (RecvCoins (F k))
  defaultSend : ∀ k, SendCoins (F k)
  defaultRecv : ∀ k, RecvCoins (F k)

variable (B : Data F) (D : ∀ k, Fields (F k)) (T : ∀ k, TapeFields (F k)) (sid : Sid)

abbrev machine (k : ℕ) (C : Finset (Fin 2)) :=
  Quantum.GlobalPort.bindTarget (M6HonestQPTSeed.sampled sid (B.enc k) (B.key k)
    (B.seed k) (B.table k) (B.sendDraw k) (B.recvDraw k)) k C

def codec : DepQStateCodec (machine B sid) :=
  fun k C => M6HonestQPTInit.codec (D k) (T k) sid (B.enc k) (B.key k) (B.sendDraw k) (B.recvDraw k)
    (B.defaultSend k) (B.defaultRecv k) k C

def own (k : ℕ) : WirePos (ReceiverReal.Reg (F k) Sid) :=
  ⟨Fin.val,Fin.val_injective⟩

abbrev exported := (partyWords F D).sum (realPort F D).words

abbrev lendCard (k : ℕ) (q : (Fin 2 × BatchInput (F k)) ⊕ ReceiverRuntime.Schedule (F k)) :
    Sum.elim (ReceiverReal.PL (F k) k) (ReceiverReal.NL (F k) k) q ≃ Fin 0 :=
  match q with
  | .inl _ => Equiv.equivOfIsEmpty _ _
  | .inr _ => Equiv.equivOfIsEmpty _ _

abbrev Step :=
  qWordHandleDep (machine B sid) (M6SetupWords.words F sid) (exported D)
    (M6SetupWords.presentation F sid).lend lendCard (own (F := F) (Sid := Sid)) (codec B D T sid)

theorem codec_length (k : ℕ) (C : Finset (Fin 2)) (s : (machine B sid k C).State) :
    ((codec B D T sid k C).enc s).length = (codeAt (F k) (T k) (D k) C).width :=
  wordCodec_width _ _ _

theorem preserve (p : PPTParam 2) (q : (exported D).Channel × List Bool)
    (s : (machine B sid p.secParam p.corrupted).State) (r : List Bool × List Bool)
    (hr : r ∈ OracleComp.support (Step B D T sid p q ((codec B D T sid p.secParam p.corrupted).enc s))) :
    r.2.length ≤ ((codec B D T sid p.secParam p.corrupted).enc s).length := by
  unfold Step qWordHandleDep qWordHandle at hr
  rw [OracleComp.mem_supportWith_map_iff] at hr
  obtain ⟨x,_,rfl⟩ := hr
  rw [codec_length,codec_length]

theorem normalize (w : M6HonestQPTFrame.FieldWidths F D T) (v : M6HonestQPTFrame.FieldValidity F D T)
    (hs : ComputableInPolyTime (fun k => word (sendCoins (F k) (T k)) (B.defaultSend k)) encUnary encBits)
    (hr : ComputableInPolyTime (fun k => word (recvCoins (F k) (T k) (D k)) (B.defaultRecv k)) encUnary encBits) :
    ComputableInPolyTime (fun x : PPTParam 2 × List Bool =>
      (codec B D T sid x.1.secParam x.1.corrupted).enc
        ((codec B D T sid x.1.secParam x.1.corrupted).decode x.2))
      (encProd (encPPTParam 2) encBits) encBits := by
  let E := encProd (encPPTParam 2) encBits
  have hk : ComputableInPolyTime (fun p : PPTParam 2 => p.secParam) (encPPTParam 2) encUnary := by fun_prop
  have hc : ComputableInPolyTime (fun p : PPTParam 2 => p.corrupted) (encPPTParam 2)
      (encFinite (Finset (Fin 2))) := by fun_prop
  have hp : ComputableInPolyTime (fun x : PPTParam 2 × List Bool => (x.1.secParam,x.2))
      E encSizedWord := (hk.comp (ComputableInPolyTime.fst _ _)).prod (ComputableInPolyTime.snd _ _)
  have hh (C : Finset (Fin 2)) : ComputableInPolyTime (fun x : PPTParam 2 × List Bool =>
      (codec B D T sid x.1.secParam C).enc ((codec B D T sid x.1.secParam C).decode x.2)) E encBits := by
    let c k := M6HonestQPTState.native (F k) (T k) (D k) sid (B.enc k) (B.key k) k C
    have hv : HasValidation c := valid_transfer _
      (fun k => Equiv.cast (state_eq (F k) sid (B.enc k) (B.key k) k C))
      (M6HonestQPTFrame.valid_codeAt w v C)
    let fallback k := cast (state_eq (F k) sid (B.enc k) (B.key k) k C).symm
      (M6HonestQPTInit.fallbackState C (B.defaultSend k) (B.defaultRecv k))
    have hdef : ComputableInPolyTime (fun k => word (c k) (fallback k)) encUnary encBits := by
      apply (M6HonestQPTFrame.defaultWord_ppt w C B.defaultSend B.defaultRecv hs hr).of_enc_eq
      intro k
      congr 1
      change word (codeAt (F k) (T k) (D k) C)
        (cast (state_eq (F k) sid (B.enc k) (B.key k) k C) (cast (state_eq (F k) sid (B.enc k) (B.key k) k C).symm
          (M6HonestQPTInit.fallbackState C (B.defaultSend k) (B.defaultRecv k)))) = _
      rw [cast_cast]
      rfl
    have hn := (normalize_ppt c fallback hv hdef).comp hp
    exact hn
  exact ComputableInPolyTime.finite_cases (hc.comp (ComputableInPolyTime.fst _ _)) hh

end EchoOT.BatchOT.Global.M6HonestQPTFamily
