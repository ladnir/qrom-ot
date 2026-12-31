import Batteries.Tactic.OpenPrivate
import QromOT.Regev.Oracle.Address
import QromOT.Regev.Bounds.Widths

/-! # Testing the canonical image of each native hash address -/

noncomputable section
set_option backward.isDefEq.respectTransparency false
namespace QromOT.BatchOT.Global.RegevGates

open Cslib Cslib.Quantum Cslib.Crypto.Protocols.UC Cslib.Crypto.Protocols.UC.Quantum
open Turing.MultiTapeTM ComputableInPolyTime
open QromOT.BatchOT QromOT.BatchOTq FS.Growing CertifiedNetworkPorts CertifiedPartyUniform


open AuthenticatedLayout GlobalLayout
open private encodeInput decodeInput from QromOT.Global.Authenticated.Layout

variable {P : Params} {Sid : Type} [Session Sid]

theorem canonical {w : BitString (addressBits P Sid)} {s : Sid} {a : Key P}
    (h : decodeAddress w = some (s,a)) : encodeAddress s a = w := by
  unfold decodeAddress at h
  cases hd : decode (Address P Sid) w with
  | none => simp [hd] at h
  | some y =>
    obtain ⟨j,b,z⟩ := y
    simp only [hd, Option.map_eq_some_iff] at h
    obtain ⟨x,hx,he⟩ := h
    cases he
    have hz : encodeInput (P := P) b x = z := by
      cases b <;> exact code_of_decode_eq_some hx
    unfold encodeAddress
    dsimp only
    rw [hz]
    exact code_of_decode_eq_some hd

def sw (Sid : Type) [Session Sid] (w : List Bool) := w.take (Session.wire (Sid := Sid)).width

def payload (Sid : Type) [Session Sid] (P : Params) (i : ForeignSeed.Kind) (w : List Bool) :=
  ((w.drop (Session.wire (Sid := Sid)).width).drop (header i).length).take (argCode P i).width

theorem sw_frame (s : Sid) (i : ForeignSeed.Kind) (x : ForeignSeed.Arg P i) :
    sw Sid (List.ofFn (encodeAddress s (key P i x))) = word Session.wire s := by
  rw [frame_eq,sw,frame, ← length_word Session.wire s]
  simp [List.append_assoc]

theorem payload_frame (s : Sid) (i : ForeignSeed.Kind) (x : ForeignSeed.Arg P i) :
    payload Sid P i (List.ofFn (encodeAddress s (key P i x))) = word (argCode P i) x := by
  rw [frame_eq, payload, frame, ← length_word Session.wire s, ← length_word (argCode P i) x]
  simp [List.append_assoc]

def test (Sid : Type) [Session Sid] (P : Params) (i : ForeignSeed.Kind) (w : List Bool) :=
  CertifiedSetupWords.inCode (word (Session.wire (Sid := Sid))) (sw Sid w) &&
  CertifiedSetupWords.inCode (word (argCode P i)) (payload Sid P i w) &&
  decide (frame Sid P i (sw Sid w) (payload Sid P i w) = w)

theorem test_iff (i : ForeignSeed.Kind) (w : BitString (addressBits P Sid)) :
    test Sid P i (List.ofFn w) = true ↔
      ∃ (s : Sid) (x : ForeignSeed.Arg P i), encodeAddress s (key P i x) = w := by
  simp only [test, Bool.and_eq_true, CertifiedPartyUniform.inCode_iff, decide_eq_true_eq]
  constructor
  · rintro ⟨⟨⟨s,hs⟩,⟨x,hx⟩⟩,eq⟩
    refine ⟨s,x,List.ofFn_injective ?_⟩
    rw [frame_eq,hs,hx,eq]
  · rintro ⟨s,x,rfl⟩
    rw [payload_frame,sw_frame]
    exact ⟨⟨⟨s,rfl⟩,⟨x,rfl⟩⟩,(frame_eq s i x).symm⟩

variable {X : Type} {enc : X ↪ List Bool} {k : X → ℕ} {w : X → List Bool}

theorem sw_ppt (Sid : Type) [Session Sid] (hw : ComputableInPolyTime w enc encBits) :
    ComputableInPolyTime (fun x => sw Sid (w x)) enc encBits :=
  bitsTakeWithInput hw (const _)

theorem payload_ppt (R : Row) (Sid : Type) [Session Sid] (i : ForeignSeed.Kind)
    (hk : ComputableInPolyTime k enc encUnary) (hw : ComputableInPolyTime w enc encBits) :
    ComputableInPolyTime (fun x => payload Sid (params R (k x)) i (w x)) enc encBits :=
  bitsTakeWithInput (bitsDropWithInput (bitsDropWithInput hw (const _)) (const _))
    ((argWidth R i).comp hk)

theorem test_ppt (R : Row) (Sid : Type) [Session Sid] (i : ForeignSeed.Kind)
    (hk : ComputableInPolyTime k enc encUnary) (hw : ComputableInPolyTime w enc encBits) :
    ComputableInPolyTime (fun x => test Sid (params R (k x)) i (w x)) enc encBool := by
  have hs := sw_ppt Sid hw
  have hb := payload_ppt R Sid i hk hw
  have hlen := unary_sub' (unary_sub' (unary_sub' ((RegevRateWidths.address R Sid).comp hk)
    (const (Session.wire (Sid := Sid)).width)) (const (header i).length)) ((argWidth R i).comp hk)
  have hframe := bitsAppend (bitsAppend (bitsAppend hs (const (header i))) hb)
    ((bitsReplicate false).comp hlen)
  exact (((valid_const (Session.wire (Sid := Sid))).comp (hk.prod hs)).bool_and'
    ((argValidity R i).comp (hk.prod hb))).bool_and' (decide_eq' hframe hw)

end QromOT.BatchOT.Global.RegevGates
