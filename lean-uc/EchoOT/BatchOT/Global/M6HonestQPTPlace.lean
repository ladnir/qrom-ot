import EchoOT.BatchOT.Global.M6HonestQPTTape
import EchoOT.BatchOT.Global.M6SimQPTReadAddress

/-! Canonical address order on local words followed by physical placement. -/

noncomputable section
set_option backward.isDefEq.respectTransparency false
namespace EchoOT.BatchOT.Global.M6HonestQPTAddrWord

open Cslib Cslib.Crypto.Protocols.UC.Quantum
open EchoOT.BatchOTq SessionRouting GlobalLayout M6HonestQPTOrder M6HonestQPTRecord
open Turing.MultiTapeTM ComputableInPolyTime

variable {Sid : Type} [Session Sid]

def place (sid : Sid) (h : HashPort) (aw : ℕ) (x : List Bool) : List Bool :=
  M6HonestQPTFrame.tag (M6SimQPT.addressHeader sid h) x aw

theorem place_exact {P : Params} (sid : Sid) (h : HashPort) (x : Word (h.inputBits P)) :
    place sid h (addressBits P Sid) (List.ofFn x) = List.ofFn (encode sid h x) := by
  rw [M6SimQPT.encode_readAddress]
  have ha : addressBits P Sid = Session.wire (Sid := Sid).width + 2 +
      BitCode.supWidth portIndex (fun h => BitCode.bits (h.inputBits P)) := by
    change _ + (2 + _) = _
    rw [Nat.add_assoc]
  have hh : (M6SimQPT.addressHeader sid h).length = Session.wire (Sid := Sid).width + 2 := by
    simp [M6SimQPT.addressHeader,M6PartyUniform.tagWord]
  simp only [place,M6HonestQPTFrame.tag,M6SimQPT.packedReadAddress,ha,hh,
    Nat.add_sub_cancel_left,List.length_ofFn]

theorem place_main_exact {P : Params} (sid : Sid) (x : P.Addr) :
    place sid .main (addressBits P Sid) (addrWord x) = keyWord sid x :=
  place_exact sid .main (code P.Addr x)

theorem place_lift {α : Type} {input : α ↪ List Bool} (sid : Sid) (h : HashPort)
    {aw : α → ℕ} {x : α → List Bool}
    (ha : ComputableInPolyTime aw input encUnary) (hx : ComputableInPolyTime x input encBits) :
    ComputableInPolyTime (fun a => place sid h (aw a) (x a)) input encBits :=
  M6HonestQPTFrame.tag_ppt (ComputableInPolyTime.const (M6SimQPT.addressHeader sid h)) hx ha

def physicalBatch (sid : Sid) (aw : ℕ) (ws : List (List Bool)) : List (List Bool) :=
  (canonicalWords ws).map (place sid .main aw)

theorem physicalBatch_exact {P : Params} (sid : Sid) (xs : List P.Addr) :
    physicalBatch sid (addressBits P Sid) (xs.map addrWord) = (readOrder xs.toFinset).map (keyWord sid) := by
  unfold physicalBatch
  rw [word_order,List.map_map]
  congr 1
  funext x
  exact place_main_exact sid x

theorem physicalBatch_lift {α : Type} {input : α ↪ List Bool} (sid : Sid)
    {aw : α → ℕ} {xs : α → List (List Bool)}
    (ha : ComputableInPolyTime aw input encUnary)
    (hx : ComputableInPolyTime xs input (encList encBits)) :
    ComputableInPolyTime (fun a => physicalBatch sid (aw a) (xs a)) input (encList encBits) :=
  mapWithInput (canonicalWords_ppt.comp hx)
    (f := fun a w => place sid .main (aw a) w)
    (place_lift sid .main (ha.comp (ComputableInPolyTime.fst _ _)) (ComputableInPolyTime.snd _ _))

end EchoOT.BatchOT.Global.M6HonestQPTAddrWord
