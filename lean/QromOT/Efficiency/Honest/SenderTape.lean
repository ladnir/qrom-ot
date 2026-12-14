import QromOT.Efficiency.Honest.TagCheckPPT

/-! Stored sender coins and first-message slicing. -/

noncomputable section
set_option backward.isDefEq.respectTransparency false
namespace QromOT.BatchOT.Global.HonestQPTSender

open Cslib Cslib.Crypto.Protocols.UC.Quantum
open QromOT.BatchOT QromOT.BatchOTq CertifiedNetworkPorts CertifiedNetworkCodecs HonestQPTState
open HonestQPTField
open HonestQPTFrame (FieldWidths tapeRow tapeRow_exact slice slice_append)
open Turing.MultiTapeTM

variable {P : Params}

def tapeLabels (P : Params) (tape : Word) : Word := tape.take (rows P P.labCode).width
def tapeOdd (T : TapeFields P) (tape : Word) : Word := slice tape (rows P P.labCode).width T.odd.width
def saltOff (T : TapeFields P) : ℕ := (rows P P.labCode).width + T.odd.width
def tapeSalt (T : TapeFields P) (tape : Word) : Word := slice tape (saltOff T) P.saltCode.width
def offsetOff (T : TapeFields P) : ℕ := saltOff T + P.saltCode.width
def tapeOffset (T : TapeFields P) (tape : Word) (b : Bool) : Word :=
  slice tape (offsetOff T + if b then P.offsetCode.width else 0) P.offsetCode.width
def encOff (T : TapeFields P) : ℕ := offsetOff T + 2*P.offsetCode.width
def tapeEnc (T : TapeFields P) (tape : Word) (i : ℕ) : Word :=
  tapeRow T.encryption (slice tape (encOff T) (rows P T.encryption).width) i
def outSaltOff (T : TapeFields P) : ℕ := encOff T + (rows P T.encryption).width
def tapeOutSalt (T : TapeFields P) (tape : Word) : Word := slice tape (outSaltOff T) P.outSaltCode.width

private theorem sendPacked (T : TapeFields P) (s : SendCoins P) :
    word (sendCoins P T) s = word (rows P P.labCode) s.r ++ word T.odd s.Δ₀ ++
      word P.saltCode s.η ++ word P.offsetCode s.D₀ ++ word P.offsetCode s.D₁ ++
      word (rows P T.encryption) s.enc ++ word P.outSaltCode s.ζ := by
  change word ((rows P P.labCode).prod (T.odd.prod (P.saltCode.prod (P.offsetCode.prod
    (P.offsetCode.prod ((rows P T.encryption).prod P.outSaltCode))))))
      (s.r,s.Δ₀,s.η,s.D₀,s.D₁,s.enc,s.ζ) = _
  simp only [CertifiedPartyUniform.word_prod,List.append_assoc]

theorem tapeLabels_exact (T : TapeFields P) (s : SendCoins P) :
    tapeLabels P (word (sendCoins P T) s) = word (rows P P.labCode) s.r := by
  rw [tapeLabels,sendPacked,← CertifiedPartyUniform.length_word (rows P P.labCode) s.r]
  simp only [List.append_assoc,List.take_left]

theorem tapeOdd_exact (T : TapeFields P) (s : SendCoins P) :
    tapeOdd T (word (sendCoins P T) s) = word T.odd s.Δ₀ := by
  have h := slice_append (word (rows P P.labCode) s.r) (word T.odd s.Δ₀)
    (word P.saltCode s.η ++ word P.offsetCode s.D₀ ++ word P.offsetCode s.D₁ ++
      word (rows P T.encryption) s.enc ++ word P.outSaltCode s.ζ)
  simpa only [tapeOdd,sendPacked,List.append_assoc,CertifiedPartyUniform.length_word] using h

theorem tapeSalt_exact (T : TapeFields P) (s : SendCoins P) :
    tapeSalt T (word (sendCoins P T) s) = word P.saltCode s.η := by
  have h := slice_append (word (rows P P.labCode) s.r ++ word T.odd s.Δ₀) (word P.saltCode s.η)
    (word P.offsetCode s.D₀ ++ word P.offsetCode s.D₁ ++ word (rows P T.encryption) s.enc ++ word P.outSaltCode s.ζ)
  simpa only [tapeSalt,sendPacked,saltOff,List.length_append,List.append_assoc,CertifiedPartyUniform.length_word] using h

private def offPre (T : TapeFields P) (s : SendCoins P) : Word :=
  word (rows P P.labCode) s.r ++ word T.odd s.Δ₀ ++ word P.saltCode s.η

private theorem offPre_length (T : TapeFields P) (s : SendCoins P) : (offPre T s).length = offsetOff T := by
  simp only [offPre,offsetOff,saltOff,List.length_append,CertifiedPartyUniform.length_word]

theorem tapeOffset_exact (T : TapeFields P) (s : SendCoins P) (b : Bool) :
    tapeOffset T (word (sendCoins P T) s) b = word P.offsetCode (if b then s.D₁ else s.D₀) := by
  cases b
  · have h := slice_append (offPre T s) (word P.offsetCode s.D₀)
      (word P.offsetCode s.D₁ ++ word (rows P T.encryption) s.enc ++ word P.outSaltCode s.ζ)
    rw [offPre_length] at h
    simpa only [tapeOffset,sendPacked,Bool.false_eq_true,ite_false,Nat.add_zero,
      CertifiedPartyUniform.length_word,offPre,List.append_assoc] using h
  · have h := slice_append (offPre T s ++ word P.offsetCode s.D₀) (word P.offsetCode s.D₁)
      (word (rows P T.encryption) s.enc ++ word P.outSaltCode s.ζ)
    rw [List.length_append,offPre_length] at h
    simpa only [tapeOffset,sendPacked,ite_true,List.length_append,
      CertifiedPartyUniform.length_word,offPre,List.append_assoc] using h

private def encPre (T : TapeFields P) (s : SendCoins P) : Word :=
  offPre T s ++ word P.offsetCode s.D₀ ++ word P.offsetCode s.D₁

private theorem encPre_length (T : TapeFields P) (s : SendCoins P) : (encPre T s).length = encOff T := by
  simp only [encPre,encOff,List.length_append,offPre_length,CertifiedPartyUniform.length_word]
  omega

theorem tapeEnc_exact (T : TapeFields P) (s : SendCoins P) (i : P.Row) :
    tapeEnc T (word (sendCoins P T) s) (P.rowEnum i).val = word T.encryption (s.enc i) := by
  have he := slice_append (encPre T s) (word (rows P T.encryption) s.enc) (word P.outSaltCode s.ζ)
  rw [encPre_length] at he
  have h : slice (word (sendCoins P T) s) (encOff T) (rows P T.encryption).width =
      word (rows P T.encryption) s.enc := by
    simpa only [sendPacked,CertifiedPartyUniform.length_word,encPre,offPre,List.append_assoc] using he
  rw [tapeEnc,h,tapeRow_exact]

theorem tapeOutSalt_exact (T : TapeFields P) (s : SendCoins P) :
    tapeOutSalt T (word (sendCoins P T) s) = word P.outSaltCode s.ζ := by
  have he := slice_append (encPre T s ++ word (rows P T.encryption) s.enc) (word P.outSaltCode s.ζ) []
  rw [List.length_append,encPre_length] at he
  simpa only [tapeOutSalt,outSaltOff,sendPacked,CertifiedPartyUniform.length_word,
    List.append_nil,encPre,offPre,List.append_assoc] using he

def firstRow (P : Params) (K : Word) (i : ℕ) : Word := tapeRow (P.keyCode.prod (P.padCode.pi 2)) K i
def firstKey (P : Params) (K : Word) (i : ℕ) : Word := (firstRow P K i).take P.keyCode.width
def firstPad (P : Params) (K : Word) (i : ℕ) (b : Word) : Word :=
  CertifiedFixedCodec.selectPair P.padCode.width ((firstRow P K i).drop P.keyCode.width) (branch b)

theorem firstRow_exact (K : P.Flight1) (i : P.Row) :
    firstRow P (word (flight1Code P) K) (P.rowEnum i).val =
      word (P.keyCode.prod (P.padCode.pi 2)) (K i) := tapeRow_exact (P.keyCode.prod (P.padCode.pi 2)) K i

theorem firstKey_exact (K : P.Flight1) (i : P.Row) :
    firstKey P (word (flight1Code P) K) (P.rowEnum i).val = word P.keyCode (K i).1 := by
  rw [firstKey,firstRow_exact,CertifiedPartyUniform.word_prod,← CertifiedPartyUniform.length_word P.keyCode (K i).1,List.take_left]

theorem firstPad_exact (K : P.Flight1) (i : P.Row) (b : ZMod 2) :
    firstPad P (word (flight1Code P) K) (P.rowEnum i).val (word zmod2Code b) = word P.padCode ((K i).2 b) := by
  rw [firstPad,firstRow_exact,CertifiedPartyUniform.word_prod,← CertifiedPartyUniform.length_word P.keyCode (K i).1,
    List.drop_left,branch_word]
  exact CertifiedFixedCodec.selectPair_word P.padCode (K i).2 b

end QromOT.BatchOT.Global.HonestQPTSender
