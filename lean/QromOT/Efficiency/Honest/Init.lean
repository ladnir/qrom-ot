import QromOT.Efficiency.Honest.Widths

/-! # Replace only the real machine's initialization sampler -/

noncomputable section
set_option backward.isDefEq.respectTransparency false
namespace QromOT.BatchOT.Global.HonestQPTInit

open Cslib Cslib.Crypto.Protocols.UC Cslib.Crypto.Protocols.UC.Quantum
open QromOT.BatchOT QromOT.BatchOTq HonestQPTState
open Turing.MultiTapeTM Cslib.Probability

variable {P : Params}

def initialSender (s : SendCoins P) : ReceiverRealReads.Memory P := { coins := s }

def initialBoth (r : RecvCoins P) (s : SendCoins P) : OTReal.Local P :=
  { sender := initialSender s, r := r }

def initAt (C : Finset (Fin 2)) (send : ProbComp (SendCoins P)) (recv : ProbComp (RecvCoins P)) :
    ProbComp (StateAt P C) :=
  if h : C = {1} then
    (fun s => cast (ite_eq_left h).symm (initialSender s)) <$> send
  else do
    let r ← recv
    let s ← send
    pure (cast (ite_eq_right h).symm (initialBoth r s))

section Native
variable {Sid : Type} [Session Sid] [Nonempty P.Table] [Nonempty P.Seed] [Nonempty P.OutSeed]
  [Nonempty {Δ : P.L // P.π Δ = 1}] [Nonempty P.Salt] [Nonempty P.Offset] [Nonempty P.OutSalt]

/-- The tapes may come from capped resampling. The resulting state and every
activation use the same exact type and handler as the native lowered machine. -/
def protocol (sid : Sid) (encS : ProbComp P.EncCoins) (keyS : ProbComp P.KeyCoins)
    (send : ProbComp (SendCoins P)) (recv : ProbComp (RecvCoins P)) :=
  fun k C =>
    { CertifiedReal.protocol sid encS keyS k C with
      init := cast (state_eq P sid encS keyS k C).symm <$> initAt C send recv }

theorem protocol_handle (sid : Sid) (encS : ProbComp P.EncCoins) (keyS : ProbComp P.KeyCoins)
    (send : ProbComp (SendCoins P)) (recv : ProbComp (RecvCoins P)) (k : ℕ) (C : Finset (Fin 2)) :
    (protocol sid encS keyS send recv k C).handle = (CertifiedReal.protocol sid encS keyS k C).handle := rfl

theorem init_encoded (D : CertifiedNetworkCodecs.Fields P) (T : TapeFields P) (sid : Sid)
    (encS : ProbComp P.EncCoins) (keyS : ProbComp P.KeyCoins) (send : ProbComp (SendCoins P))
    (recv : ProbComp (RecvCoins P)) (k : ℕ) (C : Finset (Fin 2)) :
    (CertifiedNetworkPorts.word (native P T D sid encS keyS k C)) <$> (protocol sid encS keyS send recv k C).init =
      CertifiedNetworkPorts.word (codeAt P T D C) <$> initAt C send recv := by
  simp only [protocol, Functor.map_map]
  congr 1
  funext s
  change List.ofFn ((codeAt P T D C).enc (cast (state_eq P sid encS keyS k C)
    (cast (state_eq P sid encS keyS k C).symm s))) = _
  rw [cast_cast]
  rfl



/-- The decoder defaults to an empty protocol state with the supplied legal
tapes. This state is used only when its input word is malformed. -/
def fallbackState (C : Finset (Fin 2)) (s : SendCoins P) (r : RecvCoins P) : StateAt P C :=
  if h : C = {1} then cast (ite_eq_left h).symm (initialSender s)
  else cast (ite_eq_right h).symm (initialBoth r s)

def codec (D : CertifiedNetworkCodecs.Fields P) (T : TapeFields P) (sid : Sid)
    (encS : ProbComp P.EncCoins) (keyS : ProbComp P.KeyCoins)
    (send : ProbComp (SendCoins P)) (recv : ProbComp (RecvCoins P))
    (s : SendCoins P) (r : RecvCoins P) (k : ℕ) (C : Finset (Fin 2)) :
    WordCodec (protocol sid encS keyS send recv k C).State :=
  wordCodec (native P T D sid encS keyS k C)
    (cast (state_eq P sid encS keyS k C).symm (fallbackState C s r))

theorem codec_width (D : CertifiedNetworkCodecs.Fields P) (T : TapeFields P) (sid : Sid)
    (encS : ProbComp P.EncCoins) (keyS : ProbComp P.KeyCoins)
    (send : ProbComp (SendCoins P)) (recv : ProbComp (RecvCoins P))
    (s : SendCoins P) (r : RecvCoins P) (k : ℕ) (C : Finset (Fin 2))
    (st : (protocol sid encS keyS send recv k C).State) :
    ((codec D T sid encS keyS send recv s r k C).enc st).length = (codeAt P T D C).width :=
  wordCodec_width _ _ _

end Native

def senderBlank (P : Params) (D : CertifiedNetworkCodecs.Fields P) : List Bool :=
  let pairs := CertifiedNetworkCodecs.option (CertifiedNetworkCodecs.pairs P D)
  let packet := CertifiedNetworkCodecs.option ((CertifiedNetworkCodecs.flight4 P D).prod P.labCode)
  let msg := CertifiedNetworkCodecs.realReply P D
  List.ofFn ((pairs.prod (packet.prod (BitCode.bool.prod (msg.prod msg)))).enc
    (none,none,false,none,none))

def receiverBlank (P : Params) (D : CertifiedNetworkCodecs.Fields P) : List Bool :=
  List.ofFn (((CertifiedNetworkCodecs.option (CertifiedNetworkCodecs.choice P)).prod (receiverPhase P D)).enc
    (none,.start))

theorem word_initialSender (D : CertifiedNetworkCodecs.Fields P) (T : TapeFields P) (s : SendCoins P) :
    CertifiedNetworkPorts.word (sender P T D) (initialSender s) =
      CertifiedNetworkPorts.word (sendCoins P T) s ++ senderBlank P D := by
  change List.ofFn (Fin.append _ _) = _
  rw [List.ofFn_fin_append]
  rfl

set_option maxHeartbeats 1000000 in
theorem word_initialBoth (D : CertifiedNetworkCodecs.Fields P) (T : TapeFields P)
    (r : RecvCoins P) (s : SendCoins P) :
    CertifiedNetworkPorts.word (localState P T D) (initialBoth r s) =
      (CertifiedNetworkPorts.word (sendCoins P T) s ++ senderBlank P D) ++
        (CertifiedNetworkPorts.word (recvCoins P T D) r ++ receiverBlank P D) := by
  change List.ofFn (Fin.append ((sender P T D).enc (initialSender s)) (Fin.append _ _)) = _
  rw [List.ofFn_fin_append, List.ofFn_fin_append]
  exact congrArg (fun v => v ++ _) (word_initialSender D T s)

set_option maxHeartbeats 1000000 in
theorem encode_tape_init (D : CertifiedNetworkCodecs.Fields P) (T : TapeFields P)
    (send : ProbComp (SendCoins P)) (recv : ProbComp (RecvCoins P)) (C : Finset (Fin 2)) :
    CertifiedNetworkPorts.word (codeAt P T D C) <$> initAt C send recv =
      if C = {1} then (fun s => s ++ senderBlank P D) <$>
        (CertifiedNetworkPorts.word (sendCoins P T) <$> send)
      else (do
        let r ← CertifiedNetworkPorts.word (recvCoins P T D) <$> recv
        let s ← CertifiedNetworkPorts.word (sendCoins P T) <$> send
        pure ((s ++ senderBlank P D) ++ (r ++ receiverBlank P D))) := by
  by_cases h : C = {1}
  · simp only [initAt, dite_eq_left h, ite_eq_left h, codeAt, Functor.map_map]
    apply congrArg (fun f => f <$> send)
    funext s
    change List.ofFn ((sender P T D).enc
      (cast (ite_eq_left h) (cast (ite_eq_left h).symm (initialSender s)))) = _
    rw [cast_cast]
    exact word_initialSender D T s
  · simp only [initAt, dite_eq_right h, ite_eq_right h, codeAt, map_bind, map_pure, bind_map_left]
    apply bind_congr
    intro r
    apply bind_congr
    intro s
    congr 1
    change List.ofFn ((localState P T D).enc
      (cast (ite_eq_right h) (cast (ite_eq_right h).symm (initialBoth r s)))) = _
    rw [cast_cast]
    exact word_initialBoth D T r s




private theorem option_zero {X : Type} (c : BitCode X) :
    (CertifiedNetworkCodecs.option c).enc none = fun _ => false := by
  unfold CertifiedNetworkCodecs.option
  rw [BitCode.transfer_enc]
  apply tag_zero
  rfl

private theorem ofFn_prod {X Y : Type} (a : BitCode X) (b : BitCode Y) (x : X) (y : Y) :
    List.ofFn ((a.prod b).enc (x,y)) = List.ofFn (a.enc x) ++ List.ofFn (b.enc y) :=
  List.ofFn_fin_append _ _

def senderBlankWidth (P : Params) (D : CertifiedNetworkCodecs.Fields P) : ℕ :=
  (CertifiedNetworkCodecs.option (CertifiedNetworkCodecs.pairs P D)).width +
    ((CertifiedNetworkCodecs.option ((CertifiedNetworkCodecs.flight4 P D).prod P.labCode)).width + (1 +
      ((CertifiedNetworkCodecs.realReply P D).width + (CertifiedNetworkCodecs.realReply P D).width)))

def receiverBlankWidth (P : Params) (D : CertifiedNetworkCodecs.Fields P) : ℕ :=
  (CertifiedNetworkCodecs.option (CertifiedNetworkCodecs.choice P)).width + (receiverPhase P D).width

theorem senderBlank_zero (P : Params) (D : CertifiedNetworkCodecs.Fields P) :
    senderBlank P D = List.replicate (senderBlankWidth P D) false := by
  unfold senderBlank senderBlankWidth
  simp only [ofFn_prod, CertifiedNetworkCodecs.realReply, option_zero, List.ofFn_const]
  have hb : List.ofFn (BitCode.bool.enc false) = List.replicate 1 false := rfl
  rw [hb]
  simp only [← List.replicate_add]

theorem receiverBlank_zero (P : Params) (D : CertifiedNetworkCodecs.Fields P) :
    receiverBlank P D = List.replicate (receiverBlankWidth P D) false := by
  simp only [receiverBlank, receiverBlankWidth, ofFn_prod, option_zero, initialPhase_zero,
    List.ofFn_const, List.replicate_add]


section InitPPT

open ComputableInPolyTime

variable {α : Type} {input : α ↪ List Bool}

/-- Charge precisely the two independent tape draws and the packing of their
encoded bytes. The sender-only case performs no receiver draw. -/
theorem packed_ppt (s r : α → ProbComp (List Bool))
    (senderPad receiverPad : α → List Bool) (special : α → Prop) [∀ a, Decidable (special a)]
    (hs : IsPPTOn input encBits s) (hr : IsPPTOn input encBits r)
    (hpS : ComputableInPolyTime senderPad input encBits)
    (hpR : ComputableInPolyTime receiverPad input encBits)
    (hb : ComputableInPolyTime (fun a => decide (special a)) input encBool) :
    IsPPTOn input encBits (fun a =>
      if special a then (fun w => w ++ senderPad a) <$> s a
      else (do
        let y ← r a
        let x ← s a
        pure ((x ++ senderPad a) ++ (y ++ receiverPad a)))) := by
  apply IsOraclePPTOn.isPPTOn
  simp only [apply_ite, ProbOracleComp.sample_map, ProbOracleComp.sample_bind, ProbOracleComp.sample_pure]
  apply IsOraclePPTOn.ite hb
  · exact (hs.isOraclePPTOn (Operation := Empty)).map_with
      (bitsAppend (snd _ _) (hpS.comp (fst _ _)))
  · apply (hr.isOraclePPTOn (Operation := Empty)).bind_with
    simp only [bind_pure_comp]
    apply (hs.isOraclePPTOn (Operation := Empty) |>.preprocess (fst input encBits)).map_with
    have i := fst (encProd input encBits) encBits
    exact bitsAppend
      (bitsAppend (snd _ _) (hpS.comp ((fst input encBits).comp i)))
      (bitsAppend ((snd input encBits).comp i) (hpR.comp ((fst input encBits).comp i)))

end InitPPT



section Family

variable (F : ℕ → Params) (D : ∀ k, CertifiedNetworkCodecs.Fields (F k))
  (T : ∀ k, TapeFields (F k)) {Sid : Type} [Session Sid]
  [∀ k, Nonempty (F k).Table] [∀ k, Nonempty (F k).Seed] [∀ k, Nonempty (F k).OutSeed]
  [∀ k, Nonempty {Δ : (F k).L // (F k).π Δ = 1}] [∀ k, Nonempty (F k).Salt]
  [∀ k, Nonempty (F k).Offset] [∀ k, Nonempty (F k).OutSalt]
  (sid : Sid) (encS : ∀ k, ProbComp (F k).EncCoins) (keyS : ∀ k, ProbComp (F k).KeyCoins)
  (send : ∀ k, ProbComp (SendCoins (F k))) (recv : ∀ k, ProbComp (RecvCoins (F k)))

/-- Strict native initialization follows from uniform samplers of the encoded
component tapes and the computable blank state words. -/
theorem init_ppt
    (hs : IsPPTOn (encPPTParam 2) encBits (fun p =>
      CertifiedNetworkPorts.word (sendCoins (F p.secParam) (T p.secParam)) <$> send p.secParam))
    (hr : IsPPTOn (encPPTParam 2) encBits (fun p =>
      CertifiedNetworkPorts.word (recvCoins (F p.secParam) (T p.secParam) (D p.secParam)) <$> recv p.secParam))
    (hpS : ComputableInPolyTime (fun p : PPTParam 2 => senderBlank (F p.secParam) (D p.secParam))
      (encPPTParam 2) encBits)
    (hpR : ComputableInPolyTime (fun p : PPTParam 2 => receiverBlank (F p.secParam) (D p.secParam))
      (encPPTParam 2) encBits) :
    IsPPTOn (encPPTParam 2) encBits (fun p =>
      (CertifiedNetworkPorts.word (native (F p.secParam) (T p.secParam) (D p.secParam) sid
        (encS p.secParam) (keyS p.secParam) p.secParam p.corrupted)) <$>
      (protocol sid (encS p.secParam) (keyS p.secParam) (send p.secParam) (recv p.secParam)
        p.secParam p.corrupted).init) := by
  have hb : ComputableInPolyTime (fun p : PPTParam 2 => decide (p.corrupted = {1}))
      (encPPTParam 2) encBool :=
    ComputableInPolyTime.decide_eq' (encB := encFinite (Finset (Fin 2)))
      (by fun_prop : ComputableInPolyTime (fun p : PPTParam 2 => p.corrupted) _ _)
      (ComputableInPolyTime.const {1})
  convert packed_ppt _ _ _ _ _ hs hr hpS hpR hb using 1
  funext p
  rw [init_encoded, encode_tape_init]

end Family


end QromOT.BatchOT.Global.HonestQPTInit
