import EchoOT.BatchOT.Global.M6SimQPTExplicitResponseFinish
import EchoOT.BatchOT.Global.M6SimQPTReceiverFlightStage

/-! # Exact strict deployed response with two adaptively chosen native read batches -/

noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 900000
namespace EchoOT.BatchOT.Global.M6SimQPTExplicit

open Cslib Cslib.Quantum Cslib.Probability Cslib.Crypto.Protocols.UC Cslib.Crypto.Protocols.UC.Quantum
open EchoOT.BatchOTq Compact Receiver.Glue M6NetworkCodecs M6NetworkPorts M6SimQPT
open M6HonestQPTField M6HonestQPTReadWord M6HonestQPTFirst M6HonestQPTState
open M6HonestQPTFrame (FieldWidths)
open M6HonestQPTRecord (entry)
open M6HonestQPTSparse (Entry table)
open M6HonestQPTTags (CheckIndex)
open Turing.MultiTapeTM ComputableInPolyTime DepWordInterface

variable {Sid : Type} [Session Sid] {F : ℕ → Params} {T : ∀ k, TapeFields (F k)}
  (D : ∀ k, Fields (F k)) (sid : Sid)
  {AQ AR : ℕ → Type} {LA : (k : ℕ) → ℕ → AQ k → Type}
  (external : Computational.Presentation (fun k => LA k k) (fun k => netSpec (AQ k) (AR k)))
  (R : ReadFields F sid) (A : Algebra F D) (B : Crypto F D T) (I : CheckIndex F D)

def responseWord (k : ℕ) (keys labels seed salt d0 d1 coins opposite : List Bool) :
    FunctionOracleComp (DeviceOperation ⊕ (imported D sid external).Channel) (List Bool) := do
  let p := fun _ : Unit => receiverEntryRead D sid external R k
  let t ← sparseStage (fun _ => firstResponseAddresses (F k) sid keys seed) (fun _ => []) p ()
  let u ← sparseStage (fun _ => secondResponseAddresses sid R A B I k keys salt seed labels t) (fun _ => t) p ()
  pure (responseFinish sid R A B I k keys labels seed salt d0 d1 coins opposite u)

theorem responseWord_exact (k : ℕ) [Nonempty (F k).Offset] (encS : ProbComp (F k).EncCoins)
    (d : Defaults (F k)) (hd : R.fallback k = d.table) (pos : WirePos (ReceiverRuntime.W (F k) Sid))
    (hp : ∀ j : ReceiverRuntime.Reg (F k) Sid, pos (.inl j) = j.val) (limit : ℕ)
    (s : ReceiverCore.Memory (F k)) (K : (F k).Flight1) (ρ : (F k).Seed) (o : (F k).Check → ZMod 2) :
    responseWord D sid external R A B I k (word (flight1Code (F k)) K) (word (rows (F k) (F k).labCode) s.r)
      (word (F k).seedCode ρ) (word (F k).saltCode s.η) (word (F k).offsetCode s.ξ.1) (word (F k).offsetCode s.ξ.2.1)
      (word (rows (F k) (T k).encryption) s.ξ.2.2) (word (checks (F k) (D k) zmod2Code) o) =
    word (flight4 (F k) (D k)) <$>
      f4Source (Ch := (imported D sid external).Channel) (fun _ : Unit => d.table) (fun _ => encS) (fun _ => s) (fun _ => K) (fun _ => ρ) (fun _ => o)
        (fun _ x => lowerRuntime sid ((imported D sid external).atParam k) (importedLend D sid external k)
          pos limit (readMain d sid x)) () := by
  unfold responseWord f4Source
  dsimp only
  simp only [firstResponseAddresses_exact,show ([] : List (List Bool)) = ([] : List (Entry (F k))).map (entry sid) from rfl]
  rw [receiver_batch_exact D sid external R k d hd pos limit hp,bind_map_left]
  simp only [map_bind,f4first]
  apply bind_congr
  intro t
  simp only [secondResponseAddresses_exact,hd]
  rw [receiver_batch_exact D sid external R k d hd pos limit hp,bind_map_left]
  apply bind_congr
  intro u
  rw [responseFinish_exact sid R A B I k encS]
  simp only [f4finish,hd,map_pure]

variable {X : Type} {i : X ↪ List Bool} {k : X → ℕ}
    {keys labels seed salt d0 d1 coins opposite : X → List Bool}

theorem responseWord_ppt (w : FieldWidths F D T) (wa : LocalWidths F) (hk : ComputableInPolyTime k i encUnary)
    (hx : ComputableInPolyTime keys i encBits) (hl : ComputableInPolyTime labels i encBits)
    (hs : ComputableInPolyTime seed i encBits) (he : ComputableInPolyTime salt i encBits)
    (h0 : ComputableInPolyTime d0 i encBits) (h1 : ComputableInPolyTime d1 i encBits)
    (hc : ComputableInPolyTime coins i encBits) (ho : ComputableInPolyTime opposite i encBits) :
    IsOraclePPTOn (Operation := DeviceOperation ⊕ (imported D sid external).Channel) i encBits
      (fun x => responseWord D sid external R A B I (k x) (keys x) (labels x) (seed x) (salt x)
        (d0 x) (d1 x) (coins x) (opposite x)) := by
  let ENC := encList encBits
  let first := fun x => sparseStage (fun _ : Unit => firstResponseAddresses (F (k x)) sid (keys x) (seed x))
    (fun _ => []) (fun _ => receiverEntryRead D sid external R (k x)) ()
  have hFirst : IsOraclePPTOn i ENC first :=
    receiver_batch_ppt D sid external R hk (firstResponseAddresses_ppt sid R w wa hk hx hs) (const [])
  let p := fst i ENC
  let l := snd i ENC
  have hNext := secondResponseAddresses_ppt sid R A B I w wa (hk.comp p) (hx.comp p)
    (he.comp p) (hs.comp p) (hl.comp p) l
  let second := fun (x : X × List (List Bool)) =>
    sparseStage (fun _ : Unit => secondResponseAddresses sid R A B I (k x.1) (keys x.1)
      (salt x.1) (seed x.1) (labels x.1) x.2) (fun _ => x.2) (fun _ => receiverEntryRead D sid external R (k x.1)) ()
  have hSecond : IsOraclePPTOn (encProd i ENC) ENC second :=
    receiver_batch_ppt D sid external R (hk.comp p) hNext l
  have hFinish := responseFinish_ppt sid R A B I w wa (hk.comp p) (hx.comp p) (hl.comp p) (hs.comp p)
    (he.comp p) (h0.comp p) (h1.comp p) (hc.comp p) (ho.comp p) l
  have hprep : ComputableInPolyTime
      (fun x : (X × List (List Bool)) × List (List Bool) => (x.1.1,x.2))
      (encProd (encProd i ENC) ENC) (encProd i ENC) := by fun_prop
  let f (x : X × List (List Bool)) (u : List (List Bool)) :=
    responseFinish sid R A B I (k x.1) (keys x.1) (labels x.1) (seed x.1) (salt x.1)
      (d0 x.1) (d1 x.1) (coins x.1) (opposite x.1) u
  have hOut : ComputableInPolyTime (fun x : (X × List (List Bool)) × List (List Bool) => f x.1 x.2)
      (encProd (encProd i ENC) ENC) encBits := hFinish.comp hprep
  have hFin := hSecond.map_with (f := f) hOut
  exact (hFirst.bind_with (second := fun a t => f (a,t) <$> second (a,t)) hFin).of_eq fun x => by
    simp only [responseWord,first,second,f,map_eq_pure_bind]
end EchoOT.BatchOT.Global.M6SimQPTExplicit
