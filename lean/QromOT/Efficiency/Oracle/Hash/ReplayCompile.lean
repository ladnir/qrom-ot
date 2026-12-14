import QromOT.Efficiency.Oracle.Hash.Overlay

namespace QromOT.BatchOT.CertifiedHash
open Cslib Global SessionRouting AuthenticatedLayout
open Turing.MultiTapeTM ComputableInPolyTime
open Cslib.Crypto.Protocols.UC

variable {A : Type} {P : A → Params} {Sid : A → Type}
  [∀ p, Session (Sid p)] [∀ p, DecidableEq (Sid p)]

abbrev ReplayParameters (A : Type) := (A × List QueryData) × List Bool

def replayEncoding (enc : A ↪ List Bool) : ReplayParameters A ↪ List Bool :=
  encProd (encodeWidthFamily enc) encBits

abbrev ReplayInputWidth (P : A → Params) (Sid : A → Type) [∀ p, Session (Sid p)]
    (p : ReplayParameters A) := InputWidth P Sid p.1

abbrev ReplayOutputWidth (P : A → Params) (p : ReplayParameters A) := OutputWidth P p.1

noncomputable def compiledBaseWord {s : A → ℕ} (sid : ∀ p, Sid p ↪ BitString (s p))
    (C : ∀ p, Codecs (P p)) (target : ∀ p, Sid p)
    (p : (A × List QueryData) × List Bool) : List Bool :=
  routedEval Prod.snd (fun u => routeWords sid C target (u.1.1, u.2))
    (fun u => encodeWords (Sid := Sid) C ((u.1.1.1, u.1.2), u.2)) p

noncomputable def replayWord {s : A → ℕ} (sid : ∀ p, Sid p ↪ BitString (s p))
    (C : ∀ p, Codecs (P p)) (target : ∀ p, Sid p)
    (p : ReplayParameters A × List Bool) : List Bool :=
  overlayEval (ReplayInputWidth P Sid p.1) (ReplayOutputWidth P p.1)
    p.1.2 p.2 (compiledBaseWord sid C target (p.1.1, p.2))

noncomputable def replayReply {s : A → ℕ} (sid : ∀ p, Sid p ↪ BitString (s p))
    (C : ∀ p, Codecs (P p)) (target : ∀ p, Sid p)
    (p : ReplayParameters A) (x : BitString (ReplayInputWidth P Sid p)) :
    BitString (ReplayOutputWidth P p) :=
  BitString.ofList _ (replayWord sid C target (p, List.ofFn x))

theorem polyTime_replayWord {enc : A ↪ List Bool} {s : A → ℕ}
    (sid : ∀ p, Sid p ↪ BitString (s p)) (C : ∀ p, Codecs (P p))
    (target : ∀ p, Sid p)
    (ha : ComputableInPolyTime (fun p => GlobalLayout.addressBits (P p) (Sid p)) enc encUnary)
    (hb : ComputableInPolyTime (fun p => GlobalLayout.answerBits (P p)) enc encUnary)
    (hr : ComputableInPolyTime (routeWords sid C target) (encProd enc encBits) routeEncoding)
    (he : ComputableInPolyTime (encodeWords (Sid := Sid) C)
      (encProd (encProd enc encBits) encBits) encBits) :
    ComputableInPolyTime (replayWord sid C target)
      (encProd (replayEncoding enc) encBits) encBits := by
  let eb := encodeWidthFamily enc
  let er := replayEncoding enc
  have hpub : ComputableInPolyTime (fun p : A × List QueryData => p.1) eb enc := fst _ _
  have hin : ComputableInPolyTime (fun p : (A × List QueryData) × List Bool => (p.1.1, p.2))
      (encProd eb encBits) (encProd enc encBits) :=
    (hpub.comp (fst _ encBits)).prod (snd _ encBits)
  have hbase : ComputableInPolyTime (compiledBaseWord sid C target) (encProd eb encBits) encBits :=
    polyTime_routedEval (snd _ _) (hr.comp hin)
      (he.comp ((hin.comp (fst _ encBits)).prod (snd _ encBits)))
  have hparam : ComputableInPolyTime (fun p : ReplayParameters A => p.1.1) er enc :=
    hpub.comp (fst _ _)
  have hinput : ComputableInPolyTime (ReplayInputWidth P Sid) er encUnary := ha.comp hparam
  have houtput : ComputableInPolyTime (ReplayOutputWidth P) er encUnary := hb.comp hparam
  have hfirst : ComputableInPolyTime (fun p : ReplayParameters A × List Bool => p.1)
      (encProd er encBits) er := fst _ _
  have hx : ComputableInPolyTime (fun p : ReplayParameters A × List Bool => p.2)
      (encProd er encBits) encBits := snd _ _
  have hframe := (snd eb encBits).comp hfirst
  have hbase' := hbase.comp (((fst eb encBits).comp hfirst).prod hx)
  exact polyTime_overlayEval (hinput.comp hfirst) (houtput.comp hfirst) hframe hx hbase'

/-- A uniform clean XOR query absorbs both the explicit seeded bank and the
actual framed cache. Hash evaluation, parsing, lookup, and XOR are compiled here;
only parameter widths and the two structural codec functions are inputs. -/
theorem exists_replayQuery {enc : A ↪ List Bool} {s : A → ℕ}
    (sid : ∀ p, Sid p ↪ BitString (s p)) (C : ∀ p, Codecs (P p))
    (target : ∀ p, Sid p)
    (ha : ComputableInPolyTime (fun p => GlobalLayout.addressBits (P p) (Sid p)) enc encUnary)
    (hb : ComputableInPolyTime (fun p => GlobalLayout.answerBits (P p)) enc encUnary)
    (hr : ComputableInPolyTime (routeWords sid C target) (encProd enc encBits) routeEncoding)
    (he : ComputableInPolyTime (encodeWords (Sid := Sid) C)
      (encProd (encProd enc encBits) encBits) encBits) :
    Nonempty (Quantum.CleanXor.Family (replayEncoding enc) (ReplayInputWidth P Sid)
      (ReplayOutputWidth P) (replayReply sid C target)) := by
  have hp : ComputableInPolyTime (fun p : ReplayParameters A => p.1.1)
      (replayEncoding enc) enc := (fst _ _).comp (fst _ _)
  exact Quantum.CleanXor.exists_family_getD (ha.comp hp) (hb.comp hp)
    (polyTime_replayWord sid C target ha hb hr he)

/-- Exact for every replay cache, independently of the program that produced it. -/
theorem replayReply_eq {s : A → ℕ} (sid : ∀ p, Sid p ↪ BitString (s p))
    (C : ∀ p, Codecs (P p)) (target : ∀ p, Sid p) (p : A)
    {k : Bool → ℕ} (seeds : DomainSeed (sid p) (C p) k)
    (d : AuthReceiverReplay.Cache (P p) (Sid p))
    (x : Word (GlobalLayout.addressBits (P p) (Sid p))) :
    replayReply sid C target ((p, nativeBank (sid p) (C p) seeds), CertifiedReplay.frame d) x =
      AuthReceiverReplay.answer
        (Programmable.answer (GlobalLayout.layout (P p) (Sid p))
          {tables := unpack (splitSeedTable (sid p) (C p) (target p) seeds)}) d x := by
  unfold replayReply replayWord
  rw [overlayEval_frame]
  have h := nativeReply_eq sid C target p seeds x
  exact congrArg (fun base => (d.lookup x).getD 0 + base) h

/-- Once the existing replay invariant relates the cache to a live state, the
same compiled query returns that state's native answer, with all overwrites. -/
theorem replayReply_live {s : A → ℕ} (sid : ∀ p, Sid p ↪ BitString (s p))
    (C : ∀ p, Codecs (P p)) (target : ∀ p, Sid p) (p : A)
    {k : Bool → ℕ} (seeds : DomainSeed (sid p) (C p) k)
    (d : AuthReceiverReplay.Cache (P p) (Sid p))
    (g : AuthReceiverReplay.Bank (P p) (Sid p))
    (h : AuthReceiverReplay.agrees (target p) d
      ⟨splitSeedTable (sid p) (C p) (target p) seeds, ProgrammableRO.empty⟩ g)
    (x : Word (GlobalLayout.addressBits (P p) (Sid p))) :
    replayReply sid C target ((p, nativeBank (sid p) (C p) seeds), CertifiedReplay.frame d) x =
      AuthReceiverReplay.bankAnswer g x := by
  rw [replayReply_eq]
  rw [← answer_native]
  simp only [read_unpack]
  exact congrFun h.2 x

omit [(p : A) → DecidableEq (Sid p)] in
/-- The compiler sees exactly the original compact replay frame, including one
marker per row and one terminal marker. -/
theorem replayEncoding_length (enc : A ↪ List Bool) (p : A)
    (bank : List QueryData) (d : AuthReceiverReplay.Cache (P p) (Sid p)) :
    (replayEncoding enc ((p, bank), CertifiedReplay.frame d)).length =
      4 * (enc p).length + 2 * (encList queryEncoding bank).length + 4 +
        d.length * (1 + GlobalLayout.addressBits (P p) (Sid p) + GlobalLayout.answerBits (P p)) := by
  simp only [replayEncoding, encodeWidthFamily, length_encProd, encBits_apply,
    CertifiedReplay.frame_length, AuthReceiverReplay.A, AuthReceiverReplay.B]
  omega

/-- Prepending a resolved batch is the existing native programming transition.
Repeated addresses within that batch and older aliases remain in the cache and
are interpreted by the checked first-match order. -/
theorem replayReply_program {s : A → ℕ} (sid : ∀ p, Sid p ↪ BitString (s p))
    (C : ∀ p, Codecs (P p)) (target : ∀ p, Sid p) (p : A)
    {k : Bool → ℕ} (seeds : DomainSeed (sid p) (C p) k)
    (d : AuthReceiverReplay.Cache (P p) (Sid p))
    (g : AuthReceiverReplay.Bank (P p) (Sid p))
    (owner : Sid p) (w : ProgrammableRO.Writes (Value (P := P p)))
    (x : Word (GlobalLayout.addressBits (P p) (Sid p))) :
    let base := Programmable.answer (GlobalLayout.layout (P p) (Sid p))
      {tables := unpack (splitSeedTable (sid p) (C p) (target p) seeds)}
    AuthReceiverReplay.answer base d = AuthReceiverReplay.bankAnswer g →
      replayReply sid C target
          ((p, nativeBank (sid p) (C p) seeds),
            CertifiedReplay.frame (AuthReceiverReplay.deltaBatch base owner w ++ d)) x =
        AuthReceiverReplay.bankAnswer
          (g.program (.component (⟨owner, none⟩ : ProgrammableRO.Position (Sid p) 2)) w).2 x := by
  dsimp only
  intro h
  rw [replayReply_eq]
  exact congrFun (AuthReceiverReplay.answer_program _ _ _ _ _ h) x

end QromOT.BatchOT.CertifiedHash
