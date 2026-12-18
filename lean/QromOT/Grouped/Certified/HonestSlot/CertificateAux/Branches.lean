import QromOT.Grouped.Certified.HonestSlot.CertificateAux.Family

/-! # X5m2 (branches): the programming, evaluation and routed-control activations

* `stateEnc_cache`: the state word after a programming step (new cache), from the normalized
  static and live words of the input word.
* `program_ppt`: the programming branch (`step_program`): the origin is a finite code
  (`finiteRead_ppt`), the accepted batch is the valid frames of the request (`writes_entries`),
  each prefixed by the framed session word of the origin (as X4m2's sender branch).
* `eval_ppt`: the evaluation branch (`step_eval`), by X4g3's `view_guarded_ppt` at the gate view
  and foreign rows of the decoded state (`view_ppt`, `rows_ppt`), then the normalized state.
* `control_ppt`: the routed control subcase (`step_routed_control`): a constant reply and the
  normalized state.
-/
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1600000
set_option synthInstance.maxSize 4096
namespace QromOT.BatchOT.Grouped.Lattice.Certified.HonestCert
open Cslib Cslib.Quantum Cslib.Probability Cslib.Crypto.Protocols.UC Cslib.Crypto.Protocols.UC.Quantum
open Cslib.Crypto.Protocols.UC.GlobalPort (Caller)
open Cslib.Crypto.Protocols.UC.Quantum.Computational
open Cslib.Crypto.Protocols.UC.ProgrammableRO (Position Writes)
open QromOT.BatchOTq QromOT.BatchOT.Grouped.Shape QromOT.BatchOT.Grouped.Shape.Encoding
open QromOT.BatchOT.Grouped.Lattice.FourWay QromOT.BatchOT.Grouped.Lattice.Certified.Seeded
open QromOT.BatchOT.Global.CertifiedGate
open QromOT.BatchOT.Global.CertifiedNetworkPorts (word readWord readWord_word)
open QromOT.BatchOT.Global.CertifiedNetworkCodecs (partyRequest partyReply)
open QromOT.BatchOT.Global.CertifiedSetupWords (inCode inCode_poly partialInv_some inCode_eq_isSome
  originEnc originDecode)
open QromOT.BatchOT.Global.CertifiedPrefix (closedWords emptyLend)
open Turing.MultiTapeTM ComputableInPolyTime
open Cslib.Encoding (encProd encBits encBool delimit undelimit dropDelimited)
open FS.Seeded FS.Growing Direct Gate HonestSlotMachine

variable {Sid : Type} [Global.Session Sid]

/-! ### Finite codes -/

/-- **A function of a finite code's decoding is polynomial time** (table lookup). -/
theorem finiteRead_ppt {α β : Type} [Finite α] (e : α ↪ List Bool) (d : α) (encB : β ↪ List Bool)
    (g : α → β) :
    ComputableInPolyTime (fun u => g ((Function.partialInv e u).getD d)) encBits encB := by
  classical
  let _ := Fintype.ofFinite α
  let T : List (List Bool × β) := (Finset.univ.toList : List α).map fun a => (e a, g a)
  have h := optionGetDWithInput (listLookup_with (encK := encBits) (encV := encB)
    (const (encIn := encBits) T) ComputableInPolyTime.id') (const (g d))
  refine h.of_enc_eq fun u => ?_
  congr 1
  cases hp : Function.partialInv e u with
  | some a =>
    rw [← partialInv_some e u a hp]
    exact (congrArg (fun o => o.getD (g d))
      (TableWords.lookup_map_injective e.injective g _ a
        (Finset.mem_toList.mpr (Finset.mem_univ a)))).symm
  | none =>
    have hn : T.lookup u = none := by
      simp only [T]
      generalize (Finset.univ.toList : List α) = l
      induction l with
      | nil => rfl
      | cons a l ih =>
        have hne : (u == e a) = false := by
          refine beq_eq_false_iff_ne.mpr fun h' => ?_
          rw [h', Function.partialInv_left e.injective] at hp
          cases hp
        simp only [List.map_cons, List.lookup, hne]
        exact ih
    rw [hn]
    rfl

/-! ### Programming on words -/

/-- The state word after replacing the cache of a decoded state. -/
theorem stateEnc_cache (k : ℕ) (s : List Bool) (c : CacheList (shape k) Sid) :
    stateEnc Sid k {stateDecode Sid k s with cache := c} =
      wordsEnc (staticNorm Sid k (staticPart s), encList (cellEnc Sid k) c,
        word (liveCode k) (toLive (stateDecode Sid k s))) := rfl

/-- Whether an origin is the functionality position of a session (programming is accepted). -/
def originFlag : Caller (Position Sid 2) → Bool
  | .component ⟨_, none⟩ => true
  | _ => false

/-- The session word of an accepted origin (`[]` otherwise). -/
def originSession : Caller (Position Sid 2) → List Bool
  | .component ⟨i, none⟩ => word Global.Session.wire i
  | _ => []

/-- The entry words of a decoded batch are the valid frames. -/
theorem writes_entries (k : ℕ) (v : List Bool) :
    (SetupWords.writesDecode setupEntry k v).map (setupEntry k) =
      (frames v).filter (inCode (setupEntry k)) := by
  unfold SetupWords.writesDecode
  induction frames v with
  | nil => rfl
  | cons a xs ih =>
    rw [List.filter_cons, List.filterMap_cons, inCode_eq_isSome]
    cases h : Function.partialInv (setupEntry k) a with
    | none => simpa [h] using ih
    | some x =>
      simp only [Option.isSome_some, ite_true, List.map_cons]
      rw [ih, partialInv_some (setupEntry k) a x h]

/-- The cell words of an accepted batch: each entry word behind the framed session word. -/
theorem lift_cells (k : ℕ) (i : Sid) (ws : Writes (shape k).Value) :
    encList (cellEnc Sid k) (CacheList.lift i ws) =
      encList encBits ((ws.map (setupEntry k)).map
        fun e => delimit (word Global.Session.wire i) ++ e) := by
  rw [encList_eq_encList_bits_map, CacheList.lift, List.map_map, List.map_map]
  rfl

/-- **The cache word after a programming step.** -/
theorem program_cache (k : ℕ) (c : Caller (Position Sid 2)) (v s : List Bool) :
    encList (cellEnc Sid k) (CacheList.program c (SetupWords.writesDecode setupEntry k v)
        (stateDecode Sid k s).cache).2 =
      if originFlag c then
        encList encBits (((frames v).filter (inCode (setupEntry k))).map
          fun e => delimit (originSession c) ++ e) ++ cacheNorm Sid k (cachePart s)
      else cacheNorm Sid k (cachePart s) := by
  rcases c with _ | _ | ⟨i, _ | _⟩
  · exact (cacheDecode_norm k _)
  · exact (cacheDecode_norm k _)
  · change encList (cellEnc Sid k) (CacheList.lift i _ ++ _) = _
    rw [encList_append, lift_cells, writes_entries]
    exact congrArg _ (cacheDecode_norm k _)
  · exact (cacheDecode_norm k _)

omit [Global.Session Sid] in
theorem program_reply (c : Caller (Position Sid 2)) (k : ℕ) (ws : Writes (shape k).Value)
    (cache : CacheList (shape k) Sid) : (CacheList.program c ws cache).1 = originFlag c := by
  rcases c with _ | _ | ⟨i, _ | _⟩ <;> rfl

section Input
variable [DecidableEq Sid] (G : GateCircuit Sid) (sid : Sid) (w : Polynomial ℕ) (fake : Bool)
  {AQ AR : ℕ → Type} {LA : (k : ℕ) → ℕ → AQ k → Type}
  (external : Presentation (fun k => LA k k) (fun k => netSpec (AQ k) (AR k)))
  {X : Type} {enc : X ↪ List Bool} {p : X → PPTParam 0} {r s : X → List Bool}
  (hk : ComputableInPolyTime (fun x => (p x).secParam) enc encUnary)
  (hr : ComputableInPolyTime r enc encBits) (hs : ComputableInPolyTime s enc encBits)
  (W : TableWords Sid)
include hk hs W

omit [DecidableEq Sid] in
/-- The static and cache words of the input state, normalized. -/
theorem keep_ppt :
    ComputableInPolyTime (fun x => (staticNorm Sid (p x).secParam (staticPart (s x)),
      cacheNorm Sid (p x).secParam (cachePart (s x)))) enc (encProd encBits encBits) :=
  (static_ppt' hk hs W).prod (cacheNorm_ppt hk
    (ComputableInPolyTime.undelimit.comp (ComputableInPolyTime.dropDelimited.comp hs)))

/-- **The evaluation branch is polynomial time.** -/
theorem eval_ppt :
    IsOraclePPTOn (Operation := DeviceOperation ⊕ Empty) enc (encProd encBits encBits)
      (fun x => step G sid w fake external (p x) (.inr false, r x) (s x)) := by
  have hg := view_guarded_ppt G sid w (view_ppt hk hs W sid) (rows_ppt hk hs W)
    WordInterface.empty (emptyLend 0) (fun x => (p x).replyBound)
  have hout := hg.map_with (f := fun x _ =>
      (([] : List Bool), stateEnc Sid (p x).secParam (stateDecode Sid (p x).secParam (s x))))
    ((const (encOut := encBits) ([] : List Bool)).prod ((norm_ppt hk hs W).comp (fst _ _)))
  refine hout.of_eq fun x => ?_
  rw [step_eval]
  rfl

/-- **The routed control subcase is polynomial time.** -/
theorem control_ppt :
    IsOraclePPTOn (Operation := DeviceOperation ⊕ Empty) enc (encProd encBits encBits)
      (fun x => step G sid w fake external (p x) (.inl (.inr ()), false :: r x) (s x)) := by
  have hnone : ComputableInPolyTime (fun x => word (partyReply (batch (p x).secParam)
      (Wire.fields (p x).secParam)) none) enc encBits :=
    (QromOT.BatchOT.Global.CertifiedPartyUniform.defaultReply_ppt batch Wire.fields Wire.n_count
      Wire.width_plain).comp' hk
  have hout := (bitsCons (const false) hnone).prod (norm_ppt hk hs W)
  exact hout.isOraclePPTOn.of_eq fun x =>
    (step_routed_control G sid w fake external (p x) (false :: r x) (s x) rfl).symm

include hr in
/-- **The programming branch is polynomial time.** -/
theorem program_ppt :
    IsOraclePPTOn (Operation := DeviceOperation ⊕ Empty) enc (encProd encBits encBits)
      (fun x => step G sid w fake external (p x) (.inr true, r x) (s x)) := by
  have hu := ComputableInPolyTime.undelimit.comp hr
  have hflag : ComputableInPolyTime
      (fun x => originFlag (Sid := Sid) (originDecode Sid (undelimit (r x)))) enc encBool :=
    (finiteRead_ppt (originEnc Sid) .adversary encBool originFlag).comp hu
  have hsw : ComputableInPolyTime
      (fun x => originSession (Sid := Sid) (originDecode Sid (undelimit (r x)))) enc encBits :=
    (finiteRead_ppt (originEnc Sid) .adversary encBits originSession).comp hu
  have hv := ComputableInPolyTime.dropDelimited.comp hr
  have hf := filterWith (test := fun q : ℕ × List Bool => inCode (setupEntry q.1) q.2)
    setupEntry_valid hk (computableInPolyTime_frames.comp hv)
  have hnew := mapWithInput (f := fun x e =>
      delimit (originSession (Sid := Sid) (originDecode Sid (undelimit (r x)))) ++ e) hf
    (bitsAppend (ComputableInPolyTime.delimit.comp (hsw.comp (fst _ _))) (snd _ _))
  have hkeep := keep_ppt hk hs W
  have hc := hflag.ite (bitsAppend (hnew.of_enc_eq (encD := encBits) fun _ => rfl) hkeep.snd')
    hkeep.snd'
  have hm := live_ppt (Sid := Sid) hk hs
  have hout := (hflag.of_enc_eq (encD := encBits) fun _ => rfl).prod
    ((hkeep.fst'.prod (hc.prod hm)).of_enc_eq (encD := encBits) fun _ => rfl)
  refine hout.isOraclePPTOn.of_eq fun x => ?_
  rw [step_program, stateEnc_cache, program_cache, program_reply]
  rfl

end Input

end QromOT.BatchOT.Grouped.Lattice.Certified.HonestCert
