import QromOT.Efficiency.Sampling.PrivateCells

/-! # Two adaptive batches for the passive reduction -/

noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2000000
namespace QromOT.BatchOT.Global.CertifiedPrivate

open Cslib Cslib.Crypto.Protocols.UC.Quantum Turing.MultiTapeTM ComputableInPolyTime
open QromOT.BatchOTq AuthenticatedLayout SessionRouting Compact
open HonestQPTSparse HonestQPTRecord HonestQPTSender
open CertifiedNetworkPorts CertifiedNetworkCodecs HonestQPTState HonestQPTField HonestQPTReadWord
open HonestQPTFrame (FieldWidths)
open HonestQPTTags (CheckIndex tagVector)
open HonestQPTFirst (LocalWidths)

variable {Sid : Type} [Session Sid] {sid : Sid} {X : Type} {enc : X ↪ List Bool}
  {F : ℕ → Params} {k : X → ℕ} {tab : ∀ x, Sid → FixedTables.Tables (F (k x))}
  {D : ∀ k, Fields (F k)} {T : ∀ k, TapeFields (F k)}

theorem Reader.both (r : Reader sid enc k tab) (S : ∀ x, Finset (F (k x)).Addr)
    (B : ∀ x, (F (k x)).Table → Finset (F (k x)).Addr)
    (hi : ComputableInPolyTime (fun x => (readOrder (S x)).map (keyWord sid)) enc (encList encBits))
    (hn : ComputableInPolyTime (fun x =>
      (readOrder (B x (tab x sid).main)).map (keyWord sid)) enc (encList encBits)) :
    ComputableInPolyTime (fun x =>
      (twice (tab x sid).main (S x) (B x)).map (entry sid)) enc (encList encBits) := by
  apply r.gather (fun x => readOrder (S x) ++ readOrder (B x (tab x sid).main))
  simp only [List.map_append]
  exact (listAppend encBits).comp (hi.prod hn)

variable (r : Reader sid enc k tab)
    (R : ReadFields F sid) (A : Algebra F D) (B : Crypto F D T)
    (O : OddWord F T) (I : CheckIndex F D)
    (w : FieldWidths F D T) (wa : LocalWidths F)
    {c : ∀ x, SendCoins (F (k x))}
    (hk : ComputableInPolyTime k enc encUnary)
    (hc : ComputableInPolyTime (fun x => word (sendCoins (F (k x)) (T (k x))) (c x)) enc encBits)

include r R A B O w wa hk hc

theorem Reader.packet {f : ∀ x, (F (k x)).Flight1}
    (hf : ComputableInPolyTime (fun x => word (flight1Code (F (k x))) (f x)) enc encBits) :
    ComputableInPolyTime (fun x => word (packetCode (F (k x)))
      (Sender.packet (tab x sid).main (c x) (f x))) enc encBits := by
  have hi := packetFirst_lift sid R w wa hk hf
  simp only [packetFirst_exact] at hi
  have h1 := r.gather (fun x => readOrder (packetReads (f x))) hi
  have hn := packetNext_lift sid R A B w wa hk hf h1
  simp only [packetNext_exact,packetReads₂_congr _ (onFirst _ _ _)] at hn
  have h2 := r.both (fun x => packetReads (f x)) (fun x => packetReads₂ (f x)) hi hn
  refine (packetFinish_lift sid R A B O w wa hk hc hf h2).of_enc_eq ?_
  intro x
  have h := onBoth (tab x sid).main (R.fallback (k x)) (packetReads (f x)) (packetReads₂ (f x))
  rw [packetFinish_exact,packet_congr _ _ h.1 h.2]

include I in
theorem Reader.tags {ρ : ∀ x, (F (k x)).Seed}
    (hs : ComputableInPolyTime (fun x => word (F (k x)).seedCode (ρ x)) enc encBits) :
    ComputableInPolyTime (fun x => word (tagVector (F (k x)) (D (k x)))
      (Sender.tags (tab x sid).main (c x) (ρ x)) ++ word (F (k x)).labCode
        (Sender.delta (tab x sid).main (c x) (ρ x))) enc encBits := by
  have hi := tagFirst_lift sid R wa hk hs
  simp only [tagFirst_exact] at hi
  have h1 := r.gather (fun x => readOrder (tagReads (ρ x))) hi
  have hn := tagNext_lift sid R A B O I w wa hk hc hs h1
  simp only [tagNext_exact,tagReads₂_congr _ _ (onFirst _ _ _)] at hn
  have h2 := r.both (fun x => tagReads (ρ x)) (fun x => tagReads₂ (c x) (ρ x)) hi hn
  refine (tagFinish_lift sid R A B O I w wa hk hc hs h2).of_enc_eq ?_
  intro x
  have h := onBoth (tab x sid).main (R.fallback (k x)) (tagReads (ρ x)) (tagReads₂ (c x) (ρ x))
  have he := Prod.mk.inj (tags_congr (c x) (ρ x) h.1 h.2)
  simp only [tagFinish_exact,he.1,he.2]

end QromOT.BatchOT.Global.CertifiedPrivate
