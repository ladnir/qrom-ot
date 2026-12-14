import EchoOT.BatchOT.Global.M6SimQPTExplicitResponseRows

/-! # Strict final response construction from the physical sparse transcript -/

noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 900000
namespace EchoOT.BatchOT.Global.M6SimQPTExplicit

open Cslib Cslib.Crypto.Protocols.UC.Quantum
open EchoOT.BatchOTq Compact Receiver.Glue Receiver.HiddenSpike M6NetworkCodecs M6NetworkPorts
open M6HonestQPTSender (range_map)
open M6HonestQPTField M6HonestQPTReadWord
open M6HonestQPTFirst (LocalWidths)
open M6HonestQPTFrame (FieldWidths)
open M6HonestQPTState (TapeFields rows)
open M6HonestQPTRecord (entry)
open M6HonestQPTSparse (Entry table)
open M6HonestQPTTags (CheckIndex)
open M6SimQPT (both checks packed_vector)
open M6PartyUniform (word_prod)
open Turing.MultiTapeTM ComputableInPolyTime

variable {Sid : Type} [Session Sid] {F : ℕ → Params} {D : ∀ k, Fields (F k)} {T : ∀ k, TapeFields (F k)}
  (sid : Sid) (R : ReadFields F sid) (A : Algebra F D) (B : Crypto F D T) (I : CheckIndex F D)

def responseFinish (k : ℕ) (keys labels seed salt d0 d1 coins opposite : List Bool) (hist : List (List Bool)) :
    List Bool :=
  let row := (List.range (Fintype.card (F k).Row)).map fun j =>
    responseRow sid R A B k j keys labels seed d0 d1 coins hist
  let tag := (List.range (Fintype.card (F k).Check)).map fun j =>
    responseTag sid R A B I k j salt seed labels opposite hist
  salt ++ d0 ++ d1 ++ row.flatten ++ tag.flatten

theorem responseFinish_exact (k : ℕ) [Nonempty (F k).Offset] (encS : ProbComp (F k).EncCoins)
    (K : (F k).Flight1) (r : (F k).Row → (F k).L) (η : (F k).Salt) (ρ : (F k).Seed)
    (ξ : RCoin (F k)) (o : (F k).Check → ZMod 2) (t : List (Entry (F k))) :
    responseFinish sid R A B I k (word (flight1Code (F k)) K) (word (rows (F k) (F k).labCode) r)
      (word (F k).seedCode ρ) (word (F k).saltCode η) (word (F k).offsetCode ξ.1) (word (F k).offsetCode ξ.2.1)
      (word (rows (F k) (T k).encryption) ξ.2.2) (word (checks (F k) (D k) zmod2Code) o) (t.map (entry sid)) =
    let U := table (R.fallback k) t
    word (flight4 (F k) (D k)) ((rowsPart (F k) encS).pkt U r η ξ K ρ, tagsO r η U o ρ) := by
  unfold responseFinish
  dsimp only
  rw [range_map, range_map]
  simp only [flight4,packetCode,rowsPart,word_prod,List.append_assoc]
  have hr : word (rows (F k) (F k).rowCtCode)
      (univCt (table (R.fallback k) t) K r ρ ξ.1 ξ.2.1 ξ.2.2) =
    ((List.finRange (Fintype.card (F k).Row)).map fun j =>
      responseRow sid R A B k j.val (word (flight1Code (F k)) K) (word (rows (F k) (F k).labCode) r)
        (word (F k).seedCode ρ) (word (F k).offsetCode ξ.1) (word (F k).offsetCode ξ.2.1)
        (word (rows (F k) (T k).encryption) ξ.2.2) (t.map (entry sid))).flatten := by
    change word ((F k).rowCtCode.pi _) (fun j => univCt (table (R.fallback k) t) K r ρ ξ.1 ξ.2.1 ξ.2.2
      ((F k).rowEnum.symm j)) = _
    rw [packed_vector]
    congr 1
    apply List.map_congr_left
    intro j _
    simpa only [Equiv.apply_symm_apply] using (responseRow_exact sid R A B k ((F k).rowEnum.symm j) K r ρ ξ t).symm
  have ht : word (checks (F k) (D k) (both zmod2Code)) (tagsO r η (table (R.fallback k) t) o ρ) =
    ((List.finRange (Fintype.card (F k).Check)).map fun j =>
      responseTag sid R A B I k j.val (word (F k).saltCode η) (word (F k).seedCode ρ)
        (word (rows (F k) (F k).labCode) r) (word (checks (F k) (D k) zmod2Code) o) (t.map (entry sid))).flatten := by
    change word ((both zmod2Code).pi _) (fun j => tagsO r η (table (R.fallback k) t) o ρ
      ((D k).checks.symm j)) = _
    rw [packed_vector]
    congr 1
    apply List.map_congr_left
    intro j _
    simpa only [Equiv.apply_symm_apply] using (responseTag_exact sid R A B I k ((D k).checks.symm j) r η ρ o t).symm
  erw [hr, ht]

variable {X : Type} {i : X ↪ List Bool} {k : X → ℕ}
    {keys labels seed salt d0 d1 coins opposite : X → List Bool} {hist : X → List (List Bool)}

theorem responseFinish_ppt (w : FieldWidths F D T) (wa : LocalWidths F)
    (hk : ComputableInPolyTime k i encUnary)
    (hx : ComputableInPolyTime keys i encBits) (hl : ComputableInPolyTime labels i encBits)
    (hs : ComputableInPolyTime seed i encBits) (he : ComputableInPolyTime salt i encBits)
    (h0 : ComputableInPolyTime d0 i encBits) (h1 : ComputableInPolyTime d1 i encBits)
    (hc : ComputableInPolyTime coins i encBits) (ho : ComputableInPolyTime opposite i encBits)
    (hh : ComputableInPolyTime hist i (encList encBits)) :
    ComputableInPolyTime (fun x => responseFinish sid R A B I (k x) (keys x) (labels x) (seed x)
      (salt x) (d0 x) (d1 x) (coins x) (opposite x) (hist x)) i encBits := by
  let p := fst i encUnary
  let j := snd i encUnary
  have hr := bitsFlatten (mapWithInput (ComputableInPolyTime.range.comp (w.rows.comp hk))
    (f := fun a j => responseRow sid R A B (k a) j (keys a) (labels a) (seed a) (d0 a) (d1 a) (coins a) (hist a))
    (responseRow_ppt sid R A B w wa (hk.comp p) j (hx.comp p) (hl.comp p) (hs.comp p)
      (h0.comp p) (h1.comp p) (hc.comp p) (hh.comp p)))
  have ht := bitsFlatten (mapWithInput (ComputableInPolyTime.range.comp (w.checks.comp hk))
    (f := fun a j => responseTag sid R A B I (k a) j (salt a) (seed a) (labels a) (opposite a) (hist a))
    (responseTag_ppt sid R A B I w wa (hk.comp p) j (he.comp p) (hs.comp p) (hl.comp p) (ho.comp p) (hh.comp p)))
  exact bitsAppend (bitsAppend (bitsAppend (bitsAppend he h0) h1) hr) ht

end EchoOT.BatchOT.Global.M6SimQPTExplicit
