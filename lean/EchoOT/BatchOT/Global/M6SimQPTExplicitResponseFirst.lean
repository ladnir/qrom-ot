import EchoOT.BatchOT.Global.M6SimQPTExplicitReceiverBatch
import EchoOT.BatchOT.Global.M6HonestQPTSenderTagPPT
import EchoOT.BatchOT.Global.M6SimQPTAddresses

/-! # The first native receiver response read batch and its uniform address builder -/

noncomputable section
set_option backward.isDefEq.respectTransparency false
namespace EchoOT.BatchOT.Global.M6SimQPTExplicit

open Cslib Cslib.Quantum Cslib.Probability Cslib.Crypto.Protocols.UC.Quantum
open EchoOT.BatchOTq Compact M6NetworkCodecs M6NetworkPorts M6SimQPT
open M6HonestQPTAddrWord M6HonestQPTSender M6HonestQPTField M6HonestQPTOrder M6HonestQPTReadWord
open M6HonestQPTFirst (LocalWidths setupAddr setupAddr_exact setupAddr_lift)
open M6HonestQPTFrame (FieldWidths)
open M6HonestQPTState (TapeFields)
open M6HonestQPTRecord (keyWord)
open M6HonestQPTTags (expansion tweak)
open Turing.MultiTapeTM ComputableInPolyTime

variable {Sid : Type} [Session Sid]

def firstResponseAddresses (P : Params) (sid : Sid) (keys seed : List Bool) : List (List Bool) :=
  let rows := List.range (Fintype.card P.Row)
  physicalBatch sid (GlobalLayout.addressBits P Sid)
    (rows.map (setupAddr P) ++ [M6HonestQPTTags.shared P] ++ (rows.map fun i => hAddr P keys [false] i) ++
      (rows.map fun i => hAddr P keys [true] i) ++ [expansion P seed,M6HonestQPTTags.tweak P seed])

theorem firstResponseAddresses_ppt {F : ℕ → Params} {D : ∀ k, Fields (F k)} {T : ∀ k, TapeFields (F k)}
    {X : Type} {i : X ↪ List Bool} {k : X → ℕ} {keys seed : X → List Bool}
    (sid : Sid) (R : ReadFields F sid) (w : FieldWidths F D T) (wa : LocalWidths F)
    (hk : ComputableInPolyTime k i encUnary) (hx : ComputableInPolyTime keys i encBits)
    (hs : ComputableInPolyTime seed i encBits) :
    ComputableInPolyTime (fun a => firstResponseAddresses (F (k a)) sid (keys a) (seed a)) i (encList encBits) := by
  let p := fst i encUnary
  let j := snd i encUnary
  let rr := ComputableInPolyTime.range.comp (w.rows.comp hk)
  have ha := mapWithInput rr (f := fun a i => setupAddr (F (k a)) i) (setupAddr_lift w wa (hk.comp p) j)
  have hh (b : Bool) := mapWithInput rr (f := fun a j => hAddr (F (k a)) (keys a) [b] j)
    (hAddr_lift w wa (hk.comp p) j (hx.comp p) (const [b]))
  have hshared := (cons encBits).comp ((addr_lift .setupShared wa hk (const [])).prod (const []))
  have hchallenge := (cons encBits).comp ((addr_lift .checkExp wa hk hs).prod
    ((cons encBits).comp ((addr_lift .tweakExp wa hk hs).prod (const []))))
  let append := listAppend encBits
  exact physicalBatch_lift sid (R.addressWidth.comp hk) (append.comp
    ((append.comp ((append.comp ((append.comp (ha.prod hshared)).prod (hh false))).prod (hh true))).prod hchallenge))

theorem firstResponseAddresses_exact (P : Params) (sid : Sid) (K : P.Flight1) (ρ : P.Seed) :
    firstResponseAddresses P sid (word (flight1Code P) K) (word P.seedCode ρ) =
      (readOrder (packetReads K ∪ tagReads ρ)).map (keyWord sid) := by
  let rs := List.finRange (Fintype.card P.Row)
  let h (x : P.Row × ZMod 2) : P.Addr := ⟨.addrH,(x.1,x.2,(K x.1).1,(K x.1).2 x.2)⟩
  let g (i : P.Row) : P.Addr := ⟨.setupRow,i⟩
  let xs := rs.map (fun i => g (P.rowEnum.symm i)) ++ [⟨.setupShared,()⟩] ++
    (rs.map (fun i => h (P.rowEnum.symm i,0))) ++ (rs.map (fun i => h (P.rowEnum.symm i,1))) ++
    M6HonestQPTAddresses.tag ρ
  have hrs : (rs.map (fun i => g (P.rowEnum.symm i))).toFinset = Finset.univ.image g := by
    ext x
    simp only [List.mem_toFinset,List.mem_map,rs,List.mem_finRange,true_and,Finset.mem_image,Finset.mem_univ]
    exact ⟨fun ⟨i,hi⟩ => ⟨P.rowEnum.symm i,hi⟩,fun ⟨i,hi⟩ => ⟨P.rowEnum i,by simpa only [Equiv.symm_apply_apply] using hi⟩⟩
  have hx : xs.toFinset = packetReads K ∪ tagReads ρ := by
    simp only [xs,List.toFinset_append,hrs,M6HonestQPTAddresses.tag_eq,packetReads,List.toFinset_cons,List.toFinset_nil]
    rw [Finset.union_assoc (Finset.univ.image g ∪ {⟨.setupShared,()⟩}) _ _, ← dualSet P.rowEnum h]
    simp [List.toFinset_append, Finset.union_assoc, rs]
  unfold firstResponseAddresses
  dsimp only
  rw [range_map,range_map,range_map,← hx,← physicalBatch_exact]
  congr 1
  simp only [xs,rs,List.map_append,List.map_map,Function.comp_def,List.map_cons,List.map_nil,List.append_assoc]
  have hs : M6HonestQPTTags.shared P = addrWord (⟨.setupShared,()⟩ : P.Addr) := addr_exact P .setupShared ()
  have he : expansion P (word P.seedCode ρ) = addrWord (⟨.checkExp,ρ⟩ : P.Addr) := addr_exact _ _ _
  have ht : M6HonestQPTTags.tweak P (word P.seedCode ρ) = addrWord (⟨.tweakExp,ρ⟩ : P.Addr) := addr_exact _ _ _
  rw [hs,he,ht]
  have hsetup : (rs.map fun j => setupAddr P j.val) = rs.map (fun j => addrWord (g (P.rowEnum.symm j))) := by
    apply List.map_congr_left
    intro j _
    simpa only [Equiv.apply_symm_apply,g] using setupAddr_exact P (P.rowEnum.symm j)
  have hb (b : ZMod 2) : (rs.map fun j => hAddr P (word (flight1Code P) K) (word zmod2Code b) j.val) =
      rs.map (fun j => addrWord (h (P.rowEnum.symm j,b))) := by
    apply List.map_congr_left
    intro j _
    simpa only [Equiv.apply_symm_apply,h] using hAddr_exact P K (P.rowEnum.symm j) b
  rw [hsetup, ← show word zmod2Code 0 = [false] by decide,
    ← show word zmod2Code 1 = [true] by decide, hb 0,hb 1]
  rfl

end EchoOT.BatchOT.Global.M6SimQPTExplicit
