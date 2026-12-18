import QromOT.Grouped.Certified.Reduction.Gate.BankParamAux.Check

/-! # R-S (banks, time): the bank check, the default banks and the parser in polynomial time

* `descOK_ppt`, `bankOK_ppt`: the descriptor and bank checks at polynomial-time widths.
* **`wellFormed_ppt`**: `WellFormed Sid k loc for` is polynomial time in `(k, loc, for)`.
* `defaultBanks_ppt`: the default banks are polynomial time in unary `k` (zero modulus words).
* `normBanks_ppt`, `bankRead_ppt`.
-/
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1600000
set_option synthInstance.maxSize 4096
namespace QromOT.BatchOT.Grouped.Lattice.Certified.Gate
open Cslib Cslib.Quantum Cslib.Crypto.Protocols.UC.Quantum
open QromOT.BatchOTq QromOT.BatchOT.Grouped.Shape QromOT.BatchOT.Grouped.Shape.Encoding
open QromOT.BatchOT.Grouped.Lattice.FourWay QromOT.BatchOT.CertifiedHash
open QromOT.BatchOT.Grouped.Lattice.Certified.Seeded
open QromOT.BatchOT.Global QromOT.BatchOT.Global.CertifiedPartyUniform
open QromOT.BatchOT.Global.CertifiedNetworkPorts
open Turing.MultiTapeTM ComputableInPolyTime
open Cslib.Encoding (encProd encBits undelimit dropDelimited)
open FS.Seeded FS.Growing

section Input
variable {X : Type} {enc : X ↪ List Bool}

theorem descOK_ppt {wd : X → Widths} {q : X → QueryData}
    (hwd : ComputableInPolyTime wd enc widthsEnc) (hq : ComputableInPolyTime q enc queryEncoding) :
    ComputableInPolyTime (fun x => descOK (wd x) (q x)) enc encBool := by
  unfold descOK
  have h1 : ComputableInPolyTime (fun x => decide ((q x).1 = ((wd x).1, (wd x).2.1))) enc encBool :=
    decide_eq' hq.fst' (hwd.fst'.prod hwd.snd'.fst')
  have h2 : ComputableInPolyTime (fun x => decide ((q x).2.1.length = (wd x).2.2 + 1)) enc
      encBool :=
    decide_eq' (length_bits.comp hq.snd'.fst') (unary_succ.comp hwd.snd'.snd')
  have htest : ComputableInPolyTime (fun p : ℕ × List Bool => decide (p.2.length = p.1))
      (encProd encUnary encBits) encBool :=
    decide_eq' (length_bits.comp (snd _ _)) (fst _ _)
  have h3 : ComputableInPolyTime (fun x => (q x).2.2.all fun c => decide (c.length = (wd x).2.2))
      enc encBool :=
    allWith htest hwd.snd'.snd' hq.snd'.snd'
  exact bool_and' h1 (bool_and' h2 h3)

theorem bankOK_ppt {wd : X → Purpose → Widths} {B : X → Bank}
    (hwd : ∀ d, ComputableInPolyTime (fun x => wd x d) enc widthsEnc)
    (hB : ComputableInPolyTime B enc bankEncoding) :
    ComputableInPolyTime (fun x => bankOK (wd x) (B x)) enc encBool := by
  unfold bankOK
  have hfst : ComputableInPolyTime (fun x => (B x).map Prod.fst) enc (encList encBits) :=
    mapWithInput (f := fun _ e => e.1) hB (snd _ _).fst'
  have h1 : ComputableInPolyTime (fun x => decide ((B x).map Prod.fst = tagList)) enc encBool :=
    decide_eq' hfst (const _)
  have h2 : ComputableInPolyTime (fun x => TableWords.purposes.all fun d =>
      ((B x).lookup (tagWord (purposeIndex d))).elim false (descOK (wd x d))) enc encBool :=
    allConst _ fun d _ => optionElimWithInput (listLookup_with hB (const _)) (const false)
      (descOK_ppt ((hwd d).comp (fst _ _)) (snd _ _))
  exact bool_and' h1 h2

theorem localWidths_ppt {k : X → ℕ} (hk : ComputableInPolyTime k enc encUnary) (d : Purpose) :
    ComputableInPolyTime (fun x => localWidths (k x) d) enc widthsEnc :=
  ((inputWidth d).comp hk).prod (((answerWidth d).comp hk).prod ((fieldWidth_ppt d).comp hk))

variable (Sid : Type) [Session Sid]

theorem foreignWidths_ppt {k : X → ℕ} (hk : ComputableInPolyTime k enc encUnary) (d : Purpose) :
    ComputableInPolyTime (fun x => foreignWidths Sid (k x) d) enc widthsEnc :=
  (unary_add' (const _) ((inputWidth d).comp hk)).prod (((answerWidth d).comp hk).prod
    ((foreignWidth_ppt (Sid := Sid) d).comp hk))

end Input

variable (Sid : Type) [Session Sid]

/-- The encoding of a security parameter and two banks. -/
abbrev banksEnc : ℕ × Bank × Bank ↪ List Bool :=
  encProd encUnary (encProd bankEncoding bankEncoding)

/-- **The bank check is polynomial time.** -/
theorem wellFormed_ppt :
    ComputableInPolyTime (fun p : ℕ × Bank × Bank => WellFormed Sid p.1 p.2.1 p.2.2) banksEnc
      encBool := by
  have hk := fst encUnary (encProd bankEncoding bankEncoding)
  have hb := snd encUnary (encProd bankEncoding bankEncoding)
  exact bool_and' (bankOK_ppt (localWidths_ppt hk) hb.fst')
    (bankOK_ppt (foreignWidths_ppt Sid hk) hb.snd')

theorem nullBank_ppt {wd : ℕ → Purpose → Widths}
    (hwd : ∀ d, ComputableInPolyTime (fun k => wd k d) encUnary widthsEnc) :
    ComputableInPolyTime (fun k => nullBank (wd k)) encUnary bankEncoding := by
  unfold nullBank TableWords.bankOf
  refine mapConst _ fun d _ => (const _).prod ?_
  unfold nullDesc
  have h := hwd d
  exact (h.fst'.prod h.snd'.fst').prod
    (((bitsReplicate false).comp (unary_succ.comp h.snd'.snd')).prod (const []))

/-- **The default banks are polynomial time** in unary `k` (no modulus is computed). -/
theorem defaultBanks_ppt :
    ComputableInPolyTime (fun k => (defaultLoc k, defaultFor Sid k)) encUnary
      (encProd bankEncoding bankEncoding) :=
  (nullBank_ppt (localWidths_ppt id')).prod (nullBank_ppt (foreignWidths_ppt Sid id'))

/-- **Normalizing the banks is polynomial time.** -/
theorem normBanks_ppt :
    ComputableInPolyTime (fun p : ℕ × Bank × Bank => normBanks Sid p.1 p.2) banksEnc
      (encProd bankEncoding bankEncoding) := by
  unfold normBanks
  exact (wellFormed_ppt Sid).ite (snd _ _) ((defaultBanks_ppt Sid).comp (fst _ _))

/-- **Parsing a bank word is polynomial time.** -/
theorem bankRead_ppt : ComputableInPolyTime bankRead encBits bankEncoding :=
  mapWithInput (f := fun _ f => (undelimit f, queryOfBits (dropDelimited f)))
    computableInPolyTime_frames
    ((ComputableInPolyTime.undelimit.comp (snd _ _)).prod
      (queryOfBits_ppt.comp (ComputableInPolyTime.dropDelimited.comp (snd _ _))))

end QromOT.BatchOT.Grouped.Lattice.Certified.Gate
