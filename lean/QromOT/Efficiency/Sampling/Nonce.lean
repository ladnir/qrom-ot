import QromOT.Efficiency.Sampling.Project

/-! # Shared first-flight programming for the simulator and both key tests -/

noncomputable section
namespace QromOT.BatchOT.Global.CertifiedRows
open Cslib Cslib.Quantum Cslib.Crypto.Protocols.UC Cslib.Crypto.Protocols.UC.Quantum
open QromOT.BatchOTq Compact AuthenticatedLayout CertifiedNetworkPorts CertifiedSetupWords
open Turing.MultiTapeTM ComputableInPolyTime CertifiedFixed
open HonestQPTOrder HonestQPTAddrWord HonestQPTRecord HonestQPTField
open SimQPT (mainWord encode_readAddress packedReadAddress_ppt)
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 750000

variable {Sid : Type} [Session Sid] {F : ℕ → Params} {D : ∀ k, CertifiedNetworkCodecs.Fields (F k)}
    {X : Type} {enc : X ↪ List Bool} {k : X → ℕ}

open QromOT.BatchOT HonestQPTState CertifiedPartyUniform
open HonestQPTFrame (FieldWidths)
open SimQPT (nonce both)
variable [∀ k, Nonempty (F k).Row] {T : ∀ k, TapeFields (F k)}
    {n : ∀ x, FirstNonce (F (k x))}
    {K : ∀ x, (F (k x)).Row → ZMod 2 → (F (k x)).Key}

theorem nonce_write_ppt (sid : Sid) (w : WriteFields F D)
    (t : FieldWidths F D T)
    (hk : ComputableInPolyTime k enc encUnary)
    (hn : ComputableInPolyTime (fun x => word (nonce (F (k x))) (n x)) enc encBits)
    (hK : ∀ a, ComputableInPolyTime (fun p : X × ℕ =>
      word (F (k p.1)).keyCode (K p.1 (atRow (F (k p.1)) p.2) a)) (encProd enc encUnary) encBits) :
    ComputableInPolyTime (fun x =>
      encList (entryEnc (F (k x)) sid) (AuthSender.write (firstFlight (n x)) (firstPads (n x)) (K x)))
      enc encBits := by
  let c := fun k => both (F k).padCode
  let r := fun k => (F k).keyCode.prod ((c k).prod (c k))
  have hw : HasWidth c := width_pi t.pad (const 2)
  have hr : HasWidth r := width_prod t.key (width_prod hw hw)
  have hv := projectRow (F := F) (k := k) (c := fun x => r (k x)) (f := n)
    (w.rows.comp hk) (hr.comp hk) hn
  let j := fun p : X × ℕ => k p.1
  let u := fun p : X × ℕ => n p.1 (atRow (F (j p)) p.2)
  have hj := hk.comp (fst enc encUnary)
  have hkey := projectLeft (v := u) (c := fun p => (F (j p)).keyCode)
    (d := fun p => (c (j p)).prod (c (j p))) (t.key.comp hj) hv
  have htail := projectRight (v := u) (c := fun p => (F (j p)).keyCode)
    (d := fun p => (c (j p)).prod (c (j p))) (t.key.comp hj) hv
  have hp := projectLeft (v := fun p => (u p).2) (c := fun p => c (j p))
    (d := fun p => c (j p)) (hw.comp hj) htail
  have hz := projectRight (v := fun p => (u p).2) (c := fun p => c (j p))
    (d := fun p => c (j p)) (hw.comp hj) htail
  exact write_ppt (f := fun x => firstFlight (n x)) (z := fun x => firstPads (n x))
    (K := K) sid w hk hkey
    (projectPair (c := fun p => (F (j p)).padCode) (f := fun p => (u p).2.1) (t.pad.comp hj) hp)
    (projectPair (c := fun p => (F (j p)).padCode) (f := fun p => (u p).2.2) (t.pad.comp hj) hz) hK

end QromOT.BatchOT.Global.CertifiedRows
