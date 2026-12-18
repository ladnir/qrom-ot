import QromOT.Grouped.Certified.Sender.CertificateAux.Codec
import QromOT.Grouped.Certified.Sender.Assembly

/-! # X4m2 (boot): the boot of the certified sender machine and its gate run

The certified family boots from the input word of the slot assemblies,

  `slotInput z side c k τ x = inputWord τ (contextWord k (c k)) (sideAux z side k) x`

(`slotInput_eq`), whose auxiliary part is `sideAux z side k = encProd (z k, side k)`: the tester's
word first, the machine's side word second (the opposite order of X4m1's `auxWord`). The side
word of the sender family is

  `sideWord q sl = encProd encUnary encBits (q, word slotCode sl)`:

the tape format `q` (the public-evaluation budget, an arbitrary polynomially bounded function,
hence carried in unary) and the slots `(b, A, a)`.

* `bootFrom Sid k w`: parse the side word (`formatOf`, `slotsFrom`), decode the tape at that
  format (`readSome (tapeCode Sid k q)`; `defaultState` on failure) and return X4m1's `tapeState`
  at the boot challenge. `bootFrom_input`: on a slot input it is the tape state of the gate run.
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
open Turing.MultiTapeTM
open Cslib.Encoding (encProd encBits delimit undelimit dropDelimited undelimit_delimit_append
  dropDelimited_delimit_append)
open FS.Seeded FS.Growing Direct Gate SenderMachine

variable {Sid : Type} [Global.Session Sid]

/-! ### The side word -/

/-- **The side word** of the sender family: the tape format in unary, then the slot word. -/
def sideWord (q : ℕ) (sl : Slots) : List Bool := encProd encUnary encBits (q, word slotCode sl)

/-- The side part of an input word (after the tester's word). -/
def sidePart (w : List Bool) : List Bool := dropDelimited (auxPart w)

/-- The tape format carried by an input word. -/
def formatOf (w : List Bool) : ℕ := (undelimit (sidePart w)).length

/-- The slots carried by an input word (`(0, ∅, 0)` if the slot word is not a code word). -/
def slotsFrom (w : List Bool) : Slots := readWord slotCode (0, ∅, 0) (dropDelimited (sidePart w))

theorem slotInput_eq (z side : ℕ → List Bool) (c : ∀ k, Context k) (k : ℕ) (τ x : List Bool) :
    slotInput z side c k τ x = inputWord τ (contextWord k (c k)) (sideAux z side k) x := rfl

section Parts
variable (z : ℕ → List Bool) (c : ∀ k, Context k) (q : ℕ → ℕ) (sl : ℕ → Slots) (k : ℕ)
  (τ x : List Bool)

theorem sidePart_input :
    sidePart (slotInput z (fun k => sideWord (q k) (sl k)) c k τ x) = sideWord (q k) (sl k) := by
  rw [sidePart, slotInput_eq, auxPart_input, sideAux]
  simp only [Cslib.Encoding.encProd_apply, encBits_apply, dropDelimited_delimit_append]

@[simp] theorem formatOf_input :
    formatOf (slotInput z (fun k => sideWord (q k) (sl k)) c k τ x) = q k := by
  rw [formatOf, sidePart_input, sideWord]
  simp only [Cslib.Encoding.encProd_apply, undelimit_delimit_append]
  exact List.length_replicate

@[simp] theorem slotsFrom_input :
    slotsFrom (slotInput z (fun k => sideWord (q k) (sl k)) c k τ x) = sl k := by
  rw [slotsFrom, sidePart_input, sideWord]
  simp only [Cslib.Encoding.encProd_apply, encBits_apply, dropDelimited_delimit_append]
  exact readWord_word slotCode _ (sl k)

end Parts

/-! ### The boot -/

variable (Sid) in
/-- **The boot of the certified sender family**: a total deterministic function of `k` and the
input word. -/
def bootFrom (k : ℕ) (w : List Bool) : SenderState Sid k :=
  match readSome (tapeCode Sid k (formatOf w)) (tapePart w) with
  | none => defaultState k
  | some t => tapeState t (slotsFrom w).1 (slotsFrom w).2.1 (slotsFrom w).2.2 (bootChallenge k w)

theorem bootFrom_of {k Q : ℕ} {w : List Bool} (hQ : formatOf w = Q) {t : SenderTape Sid k Q}
    (ht : readSome (tapeCode Sid k Q) (tapePart w) = some t) :
    bootFrom Sid k w = tapeState t (slotsFrom w).1 (slotsFrom w).2.1 (slotsFrom w).2.2
      (bootChallenge k w) := by
  subst hQ
  unfold bootFrom
  rw [ht]

/-- **The boot on a slot input** is the tape state at the challenge of the slot. -/
theorem bootFrom_input (z : ℕ → List Bool) (c : ∀ k, Context k) (q : ℕ → ℕ) (sl : ℕ → Slots)
    (k : ℕ) (t : SenderTape Sid k (q k)) (x : List Bool) :
    bootFrom Sid k (slotInput z (fun k => sideWord (q k) (sl k)) c k (tapeWord Sid k (q k) t) x) =
      tapeState t (sl k).1 (sl k).2.1 (sl k).2.2
        (challengeOf k (assembleWord (k, encProd encBits encBits (contextWord k (c k), x)))) := by
  have ht : readSome (tapeCode Sid k (q k))
      (tapePart (slotInput z (fun k => sideWord (q k) (sl k)) c k (tapeWord Sid k (q k) t) x)) =
      some t := by
    rw [slotInput_eq, tapePart_input]
    exact readSome_word _ t
  rw [bootFrom_of (formatOf_input z c q sl k _ x) ht, slotsFrom_input z c q sl k,
    slotInput_eq, bootChallenge_input]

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
