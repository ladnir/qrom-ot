import QromOT.Grouped.Certified.HonestSlot.BootProofAux.Range

/-! # X5b (default): the word of the default state

The boot returns `defaultState k` on a word that is not a tape word. Its state word is
polynomial time in unary `k` (`defaultW_ppt`): the default banks (`defaultBanks_ppt`), the empty
patch and cache, and the live word of the all-zero simulator tape's coins (zeros,
`SimState.tapeDefault_word`), the start clock and the empty lazy cache.
-/
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1600000
set_option synthInstance.maxSize 4096
namespace QromOT.BatchOT.Grouped.Lattice.Certified.HonestBoot
open Cslib Cslib.Quantum Cslib.Crypto.Protocols.UC Cslib.Crypto.Protocols.UC.Quantum
open QromOT.BatchOTq QromOT.BatchOT.Grouped.Shape QromOT.BatchOT.Grouped.Shape.Encoding
open QromOT.BatchOT.Grouped.Lattice.FourWay QromOT.BatchOT.Grouped.Lattice.Certified.Seeded
open QromOT.BatchOT.Global.CertifiedNetworkPorts (word)
open QromOT.BatchOT.Global.CertifiedPartyUniform (length_word)
open Turing.MultiTapeTM ComputableInPolyTime
open Cslib.Encoding (encProd encBits delimit)
open FS.Seeded FS.Growing Gate HonestSlotMachine HonestCert

/-- The word of the default live data: zero coins, start clock, empty lazy cache. -/
def defaultLiveW (k : ℕ) : List Bool :=
  List.replicate (Sample.sendCode k).width false ++ (List.replicate (Wire.first k).width false ++
    (List.replicate (Sample.recvCode k).width false ++
      (word (clockCode k) (clockDefault.val k) ++ word (lazyCode k) (lazyDefault.val k))))

theorem zeros_of_append {A B : List Bool} {m : ℕ} (h : A ++ B = List.replicate m false) :
    A = List.replicate A.length false ∧ B = List.replicate B.length false :=
  (List.append_eq_replicate_iff.mp h).2

variable {Sid : Type} [Global.Session Sid]

theorem defaultLive_word (k : ℕ) :
    word (liveCode k) (toLive (defaultState (Sid := Sid) k)) = defaultLiveW k := by
  have h := SimState.tapeDefault_word k
  rw [SimState.tape_word] at h
  have e8 := (zeros_of_append h).1
  have e7 := (zeros_of_append e8).1
  have e6 := (zeros_of_append e7).1
  have e5 := (zeros_of_append e6).1
  have e4 := (zeros_of_append e5).1
  have hk := (zeros_of_append e4).2
  have e3 := (zeros_of_append e4).1
  have e2 := (zeros_of_append e3).1
  have hr := (zeros_of_append e2).1
  have hs := (zeros_of_append e2).2
  rw [length_word] at hk hr hs
  change word ((State.sender k).prod ((Wire.first k).prod ((State.receiver k).prod
    ((clockCode k).prod (lazyCode k))))) ((SimState.tapeDefault.val k).s,
      (SimState.tapeDefault.val k).k, (SimState.tapeDefault.val k).r, clockDefault.val k,
        lazyDefault.val k) = _
  simp only [State.word_pair]
  rw [State.sender_word, hs, hk, State.receiver_eq, hr]
  rfl

variable (Sid) in
/-- **The word of the default state.** -/
def defaultW (k : ℕ) : List Bool :=
  encProd encBits (encProd encBits encBits)
    (staticDataEnc k (defaultLoc k, defaultFor Sid k, []), [], defaultLiveW k)

theorem defaultW_eq (k : ℕ) : stateEnc Sid k (defaultState (Sid := Sid) k) = defaultW Sid k := by
  rw [stateEnc_apply, defaultW, ← defaultLive_word (Sid := Sid) k]
  rfl

theorem defaultLiveW_ppt : ComputableInPolyTime defaultLiveW encUnary encBits :=
  bitsAppend ((bitsReplicate false).comp Sample.send_width)
    (bitsAppend ((bitsReplicate false).comp Wire.width_first)
      (bitsAppend ((bitsReplicate false).comp Sample.recv_width)
        (bitsAppend clockDefault.ppt lazyDefault.ppt)))

variable (Sid) in
theorem defaultW_ppt : ComputableInPolyTime (defaultW Sid) encUnary encBits := by
  have hb := defaultBanks_ppt Sid
  have hs : ComputableInPolyTime (fun k => staticDataEnc k (defaultLoc k, defaultFor Sid k, []))
      encUnary encBits :=
    (hb.fst'.prod (hb.snd'.prod (const (encOut := encBits) []))).of_enc_eq
      (encMid := encProd bankEncoding (encProd bankEncoding encBits)) fun _ => rfl
  exact (hs.prod ((const []).prod defaultLiveW_ppt)).of_enc_eq
    (encMid := encProd encBits (encProd encBits encBits)) fun _ => rfl

end QromOT.BatchOT.Grouped.Lattice.Certified.HonestBoot
