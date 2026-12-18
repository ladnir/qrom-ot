import QromOT.Grouped.Certified.Sender.CertificateAux.Codec
import QromOT.Grouped.Certified.Sender.Assembly

/-! # X4m2 (boot): the boot of the certified sender machine and its gate run

The certified family boots from the input word of the slot assemblies,

  `slotInput z side c k τ x = inputWord τ (contextWord k (c k)) (sideAux z side k) x`

(`slotInput_eq`), whose auxiliary part is `sideAux z side k = encProd (z k, side k)`: the tester's
word first, the machine's side word second (the opposite order of X4m1's `auxWord`). The side
word of the sender family is

  `sideWord q sl mods = encProd encUnary encBits (q, encProd encBits (encList encBits) (word slotCode sl, mods))`:

the tape format `q` (the public-evaluation budget, an arbitrary polynomially bounded function,
hence carried in unary), the slots `(b, A, a)` and the **modulus words** `mods` (audit 4, fix (b):
the moduli are non-uniform advice). The actual side word carries `trueMods Sid k`: the twelve
local moduli `modulusBits (fieldWidth k d)` then the twelve foreign moduli
`modulusBits (foreignWidth Sid k d)`, in tag order.

* `modState mods t b A a ch`: the tape state whose banks take their modulus words from `mods`
  (`localMod`, `foreignMod`) and their coefficient words from the tape's seeds, normalized by
  `normBanks`. `modState_true`: at `trueMods` it is X4m1's `tapeState`.
* `bootFrom Sid k w`: parse the side word (`formatOf`, `slotsFrom`, `modsFrom`), decode the tape
  at that format (`readSome (tapeCode Sid k q)`; `defaultState` on failure) and return
  `modState` at the boot challenge. `bootFrom_input`: on a slot input with the true moduli it is
  the tape state of the gate run.
* `senderMachine_gate_at`: X4m1's `senderMachine_gate` for a tape of any format (the format of
  the machine only enters its own `init`, which is replaced).
-/
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1600000
set_option synthInstance.maxSize 4096
namespace QromOT.BatchOT.Grouped.Lattice.Certified.SenderCert
open Cslib Cslib.Quantum Cslib.Probability Cslib.Crypto.Protocols.UC Cslib.Crypto.Protocols.UC.Quantum
open QromOT.BatchOTq QromOT.BatchOT.Grouped.Shape QromOT.BatchOT.Grouped.Shape.Encoding
open QromOT.BatchOT.Grouped.Lattice.FourWay QromOT.BatchOT.Grouped.Lattice.Certified.Seeded
open QromOT.BatchOT.Global.CertifiedNetworkPorts (word readWord readWord_word)
open QromOT.BatchOT.CertifiedHash (QueryData)
open Turing.MultiTapeTM
open Cslib.Encoding (encProd encBits delimit undelimit dropDelimited undelimit_delimit_append
  dropDelimited_delimit_append)
open FS.Seeded FS.Growing Direct Gate SenderMachine

variable {Sid : Type} [Global.Session Sid]

/-! ### The side word -/

/-- **The side word** of the sender family: the tape format in unary, then the slot word and the
modulus words. -/
def sideWord (q : ℕ) (sl : Slots) (mods : List (List Bool)) : List Bool :=
  encProd encUnary encBits (q, encProd encBits (encList encBits) (word slotCode sl, mods))

variable (Sid) in
/-- **The true modulus words**: the twelve local moduli, then the twelve foreign moduli, in tag
order. Non-uniform advice: never computed by the machine. -/
def trueMods (k : ℕ) : List (List Bool) :=
  List.ofFn (fun i : Fin 12 => Cslib.BinaryField.modulusBits (fieldWidth k (purposeIndex.symm i))) ++
    List.ofFn fun i : Fin 12 =>
      Cslib.BinaryField.modulusBits (foreignWidth Sid k (purposeIndex.symm i))

/-- The side part of an input word (after the tester's word). -/
def sidePart (w : List Bool) : List Bool := dropDelimited (auxPart w)

/-- The tape format carried by an input word. -/
def formatOf (w : List Bool) : ℕ := (undelimit (sidePart w)).length

/-- The slots carried by an input word (`(0, ∅, 0)` if the slot word is not a code word). -/
def slotsFrom (w : List Bool) : Slots :=
  readWord slotCode (0, ∅, 0) (undelimit (dropDelimited (sidePart w)))

/-- The modulus words carried by an input word. -/
def modsFrom (w : List Bool) : List (List Bool) := frames (dropDelimited (dropDelimited (sidePart w)))

theorem slotInput_eq (z side : ℕ → List Bool) (c : ∀ k, Context k) (k : ℕ) (τ x : List Bool) :
    slotInput z side c k τ x = inputWord τ (contextWord k (c k)) (sideAux z side k) x := rfl

section Parts
variable (z : ℕ → List Bool) (c : ∀ k, Context k) (q : ℕ → ℕ) (sl : ℕ → Slots)
  (mods : ℕ → List (List Bool)) (k : ℕ) (τ x : List Bool)

theorem sidePart_input :
    sidePart (slotInput z (fun k => sideWord (q k) (sl k) (mods k)) c k τ x) =
      sideWord (q k) (sl k) (mods k) := by
  rw [sidePart, slotInput_eq, auxPart_input, sideAux]
  simp only [Cslib.Encoding.encProd_apply, encBits_apply, dropDelimited_delimit_append]

@[simp] theorem formatOf_input :
    formatOf (slotInput z (fun k => sideWord (q k) (sl k) (mods k)) c k τ x) = q k := by
  rw [formatOf, sidePart_input, sideWord]
  simp only [Cslib.Encoding.encProd_apply, undelimit_delimit_append]
  exact List.length_replicate

@[simp] theorem slotsFrom_input :
    slotsFrom (slotInput z (fun k => sideWord (q k) (sl k) (mods k)) c k τ x) = sl k := by
  rw [slotsFrom, sidePart_input, sideWord]
  simp only [Cslib.Encoding.encProd_apply, encBits_apply, dropDelimited_delimit_append,
    undelimit_delimit_append]
  exact readWord_word slotCode _ (sl k)

@[simp] theorem modsFrom_input :
    modsFrom (slotInput z (fun k => sideWord (q k) (sl k) (mods k)) c k τ x) = mods k := by
  rw [modsFrom, sidePart_input, sideWord]
  simp only [Cslib.Encoding.encProd_apply, encBits_apply, dropDelimited_delimit_append,
    frames_encList]
  exact List.map_id _

end Parts

/-! ### Banks with given moduli -/

/-- The local modulus word of purpose `d`. -/
def localMod (mods : List (List Bool)) (d : Purpose) : List Bool := mods.getD (purposeIndex d) []

/-- The foreign modulus word of purpose `d`. -/
def foreignMod (mods : List (List Bool)) (d : Purpose) : List Bool :=
  mods.getD (12 + (purposeIndex d : ℕ)) []

/-- A descriptor family with its modulus words replaced. -/
def withMods (mod : Purpose → List Bool) (q : Purpose → QueryData) (d : Purpose) : QueryData :=
  ((q d).1, (mod d, (q d).2.2))

theorem localMod_true (k : ℕ) (d : Purpose) :
    localMod (trueMods Sid k) d = Cslib.BinaryField.modulusBits (fieldWidth k d) := by
  rw [localMod, trueMods, List.getD_eq_getElem _ _ (by simp; omega),
    List.getElem_append_left (by simp)]
  rw [List.getElem_ofFn]
  simp only [Fin.eta, Equiv.symm_apply_apply]

theorem foreignMod_true (k : ℕ) (d : Purpose) :
    foreignMod (trueMods Sid k) d = Cslib.BinaryField.modulusBits (foreignWidth Sid k d) := by
  rw [foreignMod, trueMods, List.getD_eq_getElem _ _ (by simp; omega),
    List.getElem_append_right (by simp)]
  simp only [List.length_ofFn, Nat.add_sub_cancel_left]
  rw [List.getElem_ofFn]
  simp only [Fin.eta, Equiv.symm_apply_apply]

theorem withMods_local (k m : ℕ) (c : Seed (polyHashes k) m) :
    withMods (localMod (trueMods Sid k)) (TableWords.localQuery k m c) =
      TableWords.localQuery k m c := by
  funext d
  rw [withMods, localMod_true]
  rfl

theorem withMods_foreign (k m : ℕ) (c : ForeignSeed (polyForeign Sid k) m) :
    withMods (foreignMod (trueMods Sid k)) (TableWords.foreignQuery Sid k m c) =
      TableWords.foreignQuery Sid k m c := by
  funext d
  rw [withMods, foreignMod_true]
  rfl

/-! ### The state of a tape with given moduli -/

theorem SenderState.ext' {k : ℕ} {s s' : SenderState Sid k} (hl : s.loc = s'.loc)
    (hf : s.for = s'.for) (hp : s.patch = s'.patch) (hc : s.cache = s'.cache)
    (hm : s.memory = s'.memory) : s = s' := by
  obtain ⟨l, f, w, p, c, m⟩ := s
  obtain ⟨l', f', w', p', c', m'⟩ := s'
  simp only at hl hf hp hc hm
  subst hl hf hp hc hm
  rfl

variable (Sid) in
/-- The banks of a tape with given modulus words, normalized. -/
def modBanks (k : ℕ) {Q : ℕ} (mods : List (List Bool)) (t : SenderTape Sid k Q) : Bank × Bank :=
  normBanks Sid k
    (TableWords.bankOf (withMods (localMod mods) (TableWords.localQuery k _ t.seed)),
      TableWords.bankOf (withMods (foreignMod mods) (TableWords.foreignQuery Sid k _ t.foreign)))

/-- **The state of a tape with given modulus words**: the normalized banks of the tape's
coefficients with these moduli, the boot patch, the empty cache and the memory of column `b`. -/
def modState {k Q : ℕ} (mods : List (List Bool)) (t : SenderTape Sid k Q) (b : (shape k).A)
    (A : Finset (shape k).A) (a : (shape k).A) (ch : Switch.Challenge (shape k)) :
    SenderState Sid k :=
  ⟨(modBanks Sid k mods t).1, (modBanks Sid k mods t).2, wellFormed_normBanks k _,
    tapePatch (rowList k) (indexList k) t b A a ch, [], t.memory b⟩

theorem modBanks_true {k Q : ℕ} (t : SenderTape Sid k Q) :
    modBanks Sid k (trueMods Sid k) t = (localBank k t.seed, foreignBank k t.foreign) := by
  rw [modBanks, withMods_local, withMods_foreign]
  exact normBanks_of (wellFormed_seeds k t.seed t.foreign)

/-- **At the true moduli** the state of a tape is X4m1's tape state. -/
theorem modState_true {k Q : ℕ} (t : SenderTape Sid k Q) (b : (shape k).A)
    (A : Finset (shape k).A) (a : (shape k).A) (ch : Switch.Challenge (shape k)) :
    modState (trueMods Sid k) t b A a ch = tapeState t b A a ch := by
  have h := modBanks_true t
  exact SenderState.ext' (congrArg Prod.fst h) (congrArg Prod.snd h) rfl rfl rfl

/-! ### The boot -/

variable (Sid) in
/-- **The boot of the certified sender family**: a total deterministic function of `k` and the
input word. -/
def bootFrom (k : ℕ) (w : List Bool) : SenderState Sid k :=
  match readSome (tapeCode Sid k (formatOf w)) (tapePart w) with
  | none => defaultState k
  | some t => modState (modsFrom w) t (slotsFrom w).1 (slotsFrom w).2.1 (slotsFrom w).2.2
      (bootChallenge k w)

theorem bootFrom_of {k Q : ℕ} {w : List Bool} (hQ : formatOf w = Q) {t : SenderTape Sid k Q}
    (ht : readSome (tapeCode Sid k Q) (tapePart w) = some t) :
    bootFrom Sid k w = modState (modsFrom w) t (slotsFrom w).1 (slotsFrom w).2.1 (slotsFrom w).2.2
      (bootChallenge k w) := by
  subst hQ
  unfold bootFrom
  rw [ht]

/-- **The boot on a slot input** carrying the true moduli is the tape state at the challenge of
the slot. -/
theorem bootFrom_input (z : ℕ → List Bool) (c : ∀ k, Context k) (q : ℕ → ℕ) (sl : ℕ → Slots)
    (k : ℕ) (t : SenderTape Sid k (q k)) (x : List Bool) :
    bootFrom Sid k (slotInput z (fun k => sideWord (q k) (sl k) (trueMods Sid k)) c k
        (tapeWord Sid k (q k) t) x) =
      tapeState t (sl k).1 (sl k).2.1 (sl k).2.2
        (challengeOf k (assembleWord (k, encProd encBits encBits (contextWord k (c k), x)))) := by
  have ht : readSome (tapeCode Sid k (q k))
      (tapePart (slotInput z (fun k => sideWord (q k) (sl k) (trueMods Sid k)) c k
        (tapeWord Sid k (q k) t) x)) = some t := by
    rw [slotInput_eq, tapePart_input]
    exact readSome_word _ t
  rw [bootFrom_of (formatOf_input z c q sl (fun k => trueMods Sid k) k _ x) ht,
    slotsFrom_input z c q sl (fun k => trueMods Sid k) k,
    modsFrom_input z c q sl (fun k => trueMods Sid k) k, slotInput_eq, bootChallenge_input,
    modState_true]

/-! ### The gate run at any tape format -/

variable [DecidableEq Sid] (G : GateCircuit Sid) (sid : Sid) (w Q : Polynomial ℕ)
  {W Ref α : Type} [Wires W] [Fintype Ref] [DecidableEq Ref]

/-- **X4m1's gate run at any tape format**: booted at a tape state, the uniform machine runs as
the clean gate machine on that tape, slots and challenge, for every caller and device. -/
theorem senderMachine_gate_at {k Q' : ℕ} (t : SenderTape Sid k Q') (b : (shape k).A)
    (A : Finset (shape k).A) (a : (shape k).A) (ch : Switch.Challenge (shape k))
    (Y : (encoding (Sid := Sid) k).CallerProgram W α) (ρ : Encoding.Device W Ref) :
    ({senderMachine G sid w Q k ∅ with init := pure (tapeState t b A a ch)} :
        QMachine _ _ _ _ _).run Y ρ =
      (gateSender G sid (rowList k) (indexList k) t b A a ch (w.eval k)).run Y ρ := by
  refine (QMachine.run_eq_of_map (gateSender G sid (rowList k) (indexList k) t b A a ch (w.eval k))
    ({senderMachine G sid w Q k ∅ with init := pure (tapeState t b A a ch)} :
      QMachine _ _ _ _ _) (ofGate t b A a ch) ?_ ?_ Y ρ).symm
  · change (ProbComp.eval (pure (tapeState t b A a ch))) =
      (ProbComp.eval (pure (t.memory b, ([] : CacheList (shape k) Sid)))).map (ofGate t b A a ch)
    rw [ProbComp.eval_pure, ProbComp.eval_pure, PMF.pure_map]
    rfl
  · rintro ((⟨i, x⟩ | _ | q) | ⟨c, _ | ws⟩) ⟨mem, cache⟩
    · exact map_pure _ _
    · exact map_pure _ _
    · refine (map_pure _ _).trans ?_
      have h := view_table_tape sid t b A a ch (mem, cache)
      change _ = pure (Sum.inr (networkAt ((ofGate t b A a ch (mem, cache)).view sid).table {0} q
          mem).1, {ofGate t b A a ch (mem, cache) with memory :=
            (networkAt ((ofGate t b A a ch (mem, cache)).view sid).table {0} q mem).2})
      rw [h]
      rfl
    · change _ <$> (_ >>= fun _ => pure _) = _ >>= fun _ => pure _
      rw [map_bind]
      exact bind_congr fun _ => map_pure _ _
    · exact map_pure _ _

end QromOT.BatchOT.Grouped.Lattice.Certified.SenderCert
