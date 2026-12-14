import QromOT.Security.Receiver.Bind.Family
import QromOT.Security.FiatShamir.Receiver.Exchange
import QromOT.Global.Oracle.Programmable
import QromOT.Security.Receiver.Bind.Uniform

/-! # Salted packet and digest in the real Fiat–Shamir receiver case -/

noncomputable section
namespace QromOT.BatchOT.Global.ReceiverHybridSource

open QromOT.BatchOTq FS Cslib Cslib.Crypto.Protocols.UC
open QromOT.BatchOTq.Receiver.Bind

variable {P : Params}

def withSalt (st : FS.State P) (η : P.Salt) : FS.State P :=
  {st with s := {st.s with η := η}}

def source (st : FS.State P) (K : P.Flight1) : P.Packet × BitVec P.wb :=
  let pkt := Sender.packet st.T st.s K
  (pkt, st.bind pkt)

/-- Replacing the hidden salt only retags the packet address. The encryption
coins, packet body and first key message are held fixed. -/
theorem source_withSalt (st : FS.State P) (η : P.Salt) (K : P.Flight1) :
    source (withSalt st η) K =
      ((η, (source st K).1.2), st.bind (η, (source st K).1.2)) := rfl

/-- Compose the response with an explicit packet-digest input. In the real
world the only choice of digest is the value read from the bind table. -/
def reply (st : FS.State P) (K : P.Flight1) (digest : BitVec P.wb) : P.Flight4 × P.L :=
  let ρ := st.H.challenge (st.H.first K, digest)
  (((source st K).1, Sender.tags st.T st.s ρ), Sender.delta st.T st.s ρ)

theorem respond_eq (st : FS.State P) (K : P.Flight1) :
    FS.respond st.T st.H st.bind st.s K = reply st K (source st K).2 := rfl

private def senderKeys (st : FS.State P) : Option P.Flight1 :=
  match st.fromReceiver, st.sender, st.sentPayload with
  | some (.keys K), none, false => some K
  | _, _, _ => none

/-- In the sole corrupt-receiver case, either delivery activates the sender
on its existing mailbox or receiver injection writes that mailbox and runs
the sender at once. All other requests leave the first-response trigger unset. -/
def responseKeys (st : FS.State P) : FS.Query P → Option P.Flight1
  | .deliver i => if i = 0 then senderKeys st else none
  | .inject i m => if i = 1 then senderKeys {st with fromReceiver := some m} else none
  | _ => none

@[simp] theorem responseKeys_withSalt (st : FS.State P) (η : P.Salt) (q : FS.Query P) :
    responseKeys (withSalt st η) q = responseKeys st q := by
  cases q <;> rfl

private theorem senderKeys_of_sent (s : FS.State P) (res : P.Flight4 × P.L)
    (h : s.sender = some res) : senderKeys s = none := by
  cases hm : s.fromReceiver
  · simp [senderKeys, hm, h]
  · rename_i m
    cases m <;> cases hf : s.sentPayload <;> simp [senderKeys, hm, h, hf]

/-- Once a sender response is recorded, no later classical or coherent
network request can trigger another first response. -/
theorem responseKeys_of_sent (s : FS.State P) (res : P.Flight4 × P.L)
    (h : s.sender = some res) (q : FS.Query P) : responseKeys s q = none := by
  cases q with
  | deliver i => simp [responseKeys, senderKeys_of_sent s res h]
  | inject i m =>
    have eh : ({s with fromReceiver := some m} : FS.State P).sender = some res := h
    simp [responseKeys, senderKeys_of_sent _ res eh]
  | read | main | bind | first | challenge => rfl

private lemma sender_response (st : FS.State P) (K : P.Flight1) (hk : senderKeys st = some K) :
    FS.senderStep st =
      let res := reply st K (source st K).2
      (some (.response res.1), {st with sender := some res, fromSender := some (.response res.1)}) := by
  unfold senderKeys at hk
  split at hk
  · cases hk
    simp [FS.senderStep, *, respond_eq]
  · contradiction

/-- The actual triggered network activation emits and records the packet that
indexes the digest read. No packet-digest input from the environment is used. -/
theorem network_response (st : FS.State P) (q : FS.Query P) (K : P.Flight1)
    (hk : responseKeys st q = some K) :
    FS.network ({1} : Finset (Fin 2)) q st =
      let res := reply st K (source st K).2
      let out := some (.response res.1)
      pure (out, {st with sender := some res, fromSender := out, fromReceiver := some (.keys K)}) := by
  cases q with
  | deliver i =>
    fin_cases i
    · have hs : senderKeys st = some K := by simpa [responseKeys] using hk
      have hin : st.fromReceiver = some (.keys K) := by
        unfold senderKeys at hs
        split at hs
        · cases hs
          assumption
        · contradiction
      simp only [FS.network]
      simp [sender_response st K hs, ← hin]
    · simp [responseKeys] at hk
  | inject i m =>
    fin_cases i
    · simp [responseKeys] at hk
    · have hs : senderKeys {st with fromReceiver := some m} = some K := by
        simpa [responseKeys] using hk
      have hm : m = .keys K := by
        unfold senderKeys at hs
        split at hs
        · cases hs
          exact Option.some.inj ‹some m = _›
        · contradiction
      subst m
      simp [FS.network, sender_response _ K hs, reply, source]
  | read | main | bind | first | challenge => simp [responseKeys] at hk

private theorem sender_noResponse_withSalt (st : FS.State P) (η : P.Salt)
    (hk : senderKeys st = none) :
    FS.senderStep (withSalt st η) = Prod.map id (withSalt · η) (FS.senderStep st) := by
  rcases st with ⟨T, G, H, r, s, c, p, rc, sc, sent, out, inbox⟩
  cases inbox <;> try cases ‹FS.Message P› <;> cases sc <;> cases sent <;>
    simp only [senderKeys] at hk
  all_goals try contradiction
  all_goals first | rfl | cases p <;> rfl

/-- Every non-triggering request commutes with replacement of the hidden
sender salt. This includes all four coherent hashes, reads, malformed or
out-of-order packets and sender delivery without pending keys. -/
theorem network_noResponse_withSalt (st : FS.State P) (η : P.Salt) (q : FS.Query P)
    (hk : responseKeys st q = none) :
    FS.network ({1} : Finset (Fin 2)) q (withSalt st η) =
      Prod.map id (withSalt · η) <$> FS.network ({1} : Finset (Fin 2)) q st := by
  cases q with
  | deliver i =>
    fin_cases i
    · simpa [FS.network, responseKeys] using
        sender_noResponse_withSalt st η (by simpa [responseKeys] using hk)
    · simp [FS.network, withSalt]
  | inject i m =>
    fin_cases i
    · simp [FS.network]
    · let u := {st with fromReceiver := some m}
      have hu : senderKeys u = none := by simpa [responseKeys, u] using hk
      simpa [FS.network, withSalt, u] using sender_noResponse_withSalt u η hu
  | read i => simp [FS.network, withSalt]
  | main | bind | first | challenge =>
    simp [FS.network, FS.gate, withSalt]

/-- Party-side offers and polls do not inspect or disclose the sender salt. -/
theorem party_withSalt (st : FS.State P) (η : P.Salt) (i : Fin 2) (x : BatchInput P) :
    FS.party ({1} : Finset (Fin 2)) i x (withSalt st η) =
      Prod.map id (withSalt · η) (FS.party ({1} : Finset (Fin 2)) i x st) := by
  rcases st with ⟨T, G, H, r, s, c, p, rc, sc, sent, out, inbox⟩
  fin_cases i <;> cases x <;> cases rc <;> simp [FS.party, withSalt]
  all_goals split <;> rfl

section Sampling

variable [Nonempty P.Table] [Nonempty P.Seed] [Nonempty P.OutSeed]
  [Nonempty {Δ : P.L // P.π Δ = 1}] [Nonempty P.Salt] [Nonempty P.Offset] [Nonempty P.OutSalt]

/-- The actual FS initializer has an independent uniform sender salt. This
law concerns initialization; preservation up to the response uses the
non-triggering step law. -/
theorem init_resalt (encS : ProbComp P.EncCoins) (keyS : ProbComp P.KeyCoins)
    (κ : ℕ) (C : Finset (Fin 2)) :
    (((FS.protocol P encS keyS κ C).init.eval).bind fun st =>
      (Cslib.Probability.PMF.uniformOfFintype P.Salt).map (withSalt st)) = (FS.protocol P encS keyS κ C).init.eval := by
  simp only [FS.protocol, ProbComp.eval_bind, ProbComp.eval_pure, PMF.bind_bind, PMF.pure_bind]
  refine congrArg _ (funext fun tables =>
    congrArg _ (funext fun first =>
    congrArg _ (funext fun challenge =>
    congrArg _ (funext fun r => ?_))))
  simpa only [← PMF.bind_pure_comp, Function.comp_def, withSalt] using
    (sendCoinsS_resalt encS (fun s =>
      PMF.pure ({ T := tables.1, bind := tables.2, H := ⟨first,challenge⟩, r, s } : FS.State P))).symm

omit [Nonempty P.Table] [Nonempty P.Seed] [Nonempty P.OutSeed]
  [Nonempty {Δ : P.L // P.π Δ = 1}] [Nonempty P.Salt] [Nonempty P.Offset] [Nonempty P.OutSalt] in
/-- A fixed source point admits exact one-entry resampling. For an adaptive
public prefix this law applies after a split that makes the point independent
of the table draw in the displayed bind. -/
theorem fixedKeys_resample {α : Type} (st : FS.State P) (K : P.Flight1)
    (observe : FS.State P → (P.Packet × BitVec P.wb) → PMF α) :
    ((Cslib.Probability.PMF.uniformOfFintype P.BindTable).bind fun G =>
      observe {st with bind := G} (source {st with bind := G} K)) =
      (Cslib.Probability.PMF.uniformOfFintype P.BindTable).bind fun G =>
        (Cslib.Probability.PMF.uniformOfFintype (BitVec P.wb)).bind fun h =>
          observe {st with bind := Function.update G (source st K).1 h} ((source st K).1, h) := by
  exact unif_point_resample (source st K).1
    (fun G h => observe {st with bind := G} ((source st K).1, h))

end Sampling
section Shadow

open FixedTables
variable {Sid : Type} [DecidableEq Sid]

/-- Install a hidden bind slice at the target session. The public prefix
uses the base family before this insertion. -/
def shadowSplice (T : Sid → Tables P) (sid : Sid) (η : P.Salt) (shadow : P.BindTable) :
    Sid → Tables P :=
  Function.update T sid { T sid with bind := (saltSlice P η).piecewise shadow (T sid).bind }

theorem shadowSplice_at (T : Sid → Tables P) (sid : Sid) (η : P.Salt)
    (G : P.BindTable) (pkt : P.Packet) (hp : pkt.1 = η) :
    (shadowSplice T sid η G sid).bind pkt = G pkt := by
  simp [shadowSplice, Finset.piecewise, mem_saltSlice.mpr hp]

/-- The eventual programming operation uses exactly the typed receiver
update, after the hidden slice is installed. -/
theorem shadowSplice_update (T : Sid → Tables P) (sid : Sid) (η : P.Salt)
    (G : P.BindTable) (pkt : P.Packet) (hp : pkt.1 = η) (h : BitVec P.wb) :
    shadowSplice T sid η (Function.update G pkt h) =
      Function.update (shadowSplice T sid η G) sid
        ((Programmable.Batch.receiver pkt h).apply (shadowSplice T sid η G sid)) := by
  have hm : pkt ∈ saltSlice P η := mem_saltSlice.mpr hp
  suffices he : (saltSlice P η).piecewise (Function.update G pkt h) (T sid).bind =
      Function.update ((saltSlice P η).piecewise G (T sid).bind) pkt h by
    simp [shadowSplice, Programmable.Batch.apply, he, Function.update_idem]
  funext p
  by_cases ep : p = pkt
  · subst p
    simp [Finset.piecewise, hm]
  · by_cases mp : p ∈ saltSlice P η
    · simp [Finset.piecewise, mp, Function.update, ep]
    · simp [Finset.piecewise, mp, Function.update, ep]

/-- Draw the adaptive public prefix first, from any base table family and
any fixed or sampled surrounding data. Its chosen key message determines
the response packet using the *same* session's main table and the actual
sender coins. Only the independent hidden slice is redrawn. The two
branches give the same joint law for the supplied continuation, which may
depend on the prefix, the full installed table family and the source pair.
Withheld delivery and all other non-triggering prefixes install nothing. -/
theorem adaptive_shadow_resample {View α : Type} (preLaw : PMF View)
    (base : View → Sid → Tables P) (sid : Sid) (coins : View → SendCoins P)
    (keys : View → Option P.Flight1)
    (finish : View → (Sid → Tables P) → Option (P.Packet × BitVec P.wb) → PMF α) :
    (preLaw.bind fun v =>
      match keys v with
      | none => finish v (base v) none
      | some K =>
        let pkt := Sender.packet (base v sid).main (coins v) K
        (Cslib.Probability.PMF.uniformOfFintype P.BindTable).bind fun G =>
          finish v (shadowSplice (base v) sid (coins v).η G) (some (pkt, G pkt))) =
    (preLaw.bind fun v =>
      match keys v with
      | none => finish v (base v) none
      | some K =>
        let pkt := Sender.packet (base v sid).main (coins v) K
        (Cslib.Probability.PMF.uniformOfFintype P.BindTable).bind fun G =>
          (Cslib.Probability.PMF.uniformOfFintype (BitVec P.wb)).bind fun h =>
            let T := shadowSplice (base v) sid (coins v).η G
            finish v (Function.update T sid ((Programmable.Batch.receiver pkt h).apply (T sid)))
              (some (pkt, h))) := by
  apply congrArg (PMF.bind preLaw)
  funext v
  cases hkey : keys v with
  | none => rfl
  | some K =>
    let pkt := Sender.packet (base v sid).main (coins v) K
    have law := unif_point_resample pkt (fun G h =>
      finish v (shadowSplice (base v) sid (coins v).η G) (some (pkt, h)))
    have hw (G : P.BindTable) (h : BitVec P.wb) :=
      shadowSplice_update (base v) sid (coins v).η G pkt rfl h
    simpa only [hw] using law

/-- Read all four session-local table fields from the shared setup. -/
def readTables (st : FS.State P) (T : Tables P) : FS.State P :=
  {st with T := T.main, bind := T.bind, H := ⟨T.first, T.challenge⟩}

theorem shadowSplice_main (T : Sid → Tables P) (sid : Sid) (η : P.Salt) (G : P.BindTable) :
    (shadowSplice T sid η G sid).main = (T sid).main := by
  simp [shadowSplice]

/-- The real digest source when the FS sender reads the shadowed shared
family. The main table and coins determine the packet before the hidden
binding table is consulted. -/
theorem source_shadowSplice (st : FS.State P) (T : Sid → Tables P) (sid : Sid)
    (G : P.BindTable) (K : P.Flight1) :
    source (readTables st (shadowSplice T sid st.s.η G sid)) K =
      let pkt := Sender.packet (T sid).main st.s K
      (pkt, G pkt) := by
  dsimp only [source, readTables]
  rw [shadowSplice_main, shadowSplice_at T sid st.s.η G (Sender.packet (T sid).main st.s K) rfl]

end Shadow
end QromOT.BatchOT.Global.ReceiverHybridSource
