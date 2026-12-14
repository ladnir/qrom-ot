import EchoOT.BatchOT.Global.Programmable
import EchoOT.BatchOT.Global.ReceiverWriteSource
import EchoOT.BatchOTq.Receiver.Bind.Chain

/-! # Salt-slice query energy for the global receiver write -/

noncomputable section
namespace EchoOT.BatchOT.Global.ReceiverSaltBound

open Cslib Cslib.Quantum Cslib.Crypto.Protocols.UC Cslib.Crypto.Protocols.UC.Quantum
open EchoOT.BatchOTq SessionRouting FourPort Programmable

variable {P : Params} {Sid : Type} {a b : ℕ}

/-- On a public query, both the SID and the bind tag must match, and the
native packet address must decode to a packet carrying the given salt. -/
def publicSlice (L : Layout P Sid a b) (sid : Sid) (salt : P.Salt) : Set (Word a) :=
  {x | L.decode x = some (sid,.bind) ∧
    (EchoOT.BatchOTq.decode P.Packet (L.address .bind x)).map Prod.fst = some salt}

theorem publicSlice_disjoint (L : Layout P Sid a b) (sid : Sid) :
    Pairwise (Function.onFun Disjoint (publicSlice L sid)) := by
  intro u v h
  apply Set.disjoint_left.mpr
  intro x hx hy
  exact h (Option.some.inj (hx.2.symm.trans hy.2))

/-- The whole public XOR gate has energy at most 2 across the salt family,
including superpositions of different SIDs and table tags. -/
theorem globalBindEnergy (L : Layout P Sid a b) (sid : Sid)
    (base : Word a → Word b) (G : P.Salt → Word a → Word b)
    (hG : ∀ salt x, x ∉ publicSlice L sid salt → G salt x = base x) :
    SumSqBound (fun salt => (xorGate (G salt) : Matrix (Word (a+b)) (Word (a+b)) ℂ) -
      (xorGate base : Matrix (Word (a+b)) (Word (a+b)) ℂ)) 2 :=
  sum_norm_sq_xorGate_sub_le base G (publicSlice L sid) (publicSlice_disjoint L sid) hG

variable [DecidableEq Sid]

/-- For the proof, vary the bind table at one SID and keep all other setup
columns and metadata fixed. -/
def withBind (st : State P Sid) (sid : Sid) (H : P.BindTable) : State P Sid :=
  { st with tables := Function.update st.tables sid { st.tables sid with bind := H } }

theorem answer_withBind_off_slice (L : Layout P Sid a b) (st : State P Sid) (sid : Sid)
    (salt : P.Salt) (H : P.BindTable) (hH : ∀ p : P.Packet, p.1 ≠ salt → H p = (st.tables sid).bind p)
    (x : Word a) (hx : x ∉ publicSlice L sid salt) :
    answer L (withBind st sid H) x = answer L st x := by
  rcases hd : L.decode x with _ | ⟨s,h⟩
  · simp [answer,hd]
  by_cases hs : s = sid
  · subst s
    cases h with
    | main => simp [answer,hd,withBind,portAnswer]
    | first => simp [answer,hd,withBind,portAnswer]
    | challenge => simp [answer,hd,withBind,portAnswer]
    | bind =>
      have he : bindFun P H (L.address .bind x) = bindFun P (st.tables sid).bind (L.address .bind x) := by
        unfold bindFun
        cases hp : EchoOT.BatchOTq.decode P.Packet (L.address .bind x) with
        | none => rfl
        | some packet =>
          have hn : packet.1 ≠ salt := by
            intro hsalt
            exact hx ⟨hd,by simp [hp,hsalt]⟩
          simp [hH packet hn]
      simp [answer,hd,withBind,portAnswer,he]
  · simp [answer,hd,withBind,Function.update,hs]

/-- Energy for the actual global evaluator when the target bind tables agree
off their salt slices. Every foreign table remains fixed in this comparison. -/
theorem programmableSaltEnergy (L : Layout P Sid a b) (st : State P Sid) (sid : Sid)
    (H : P.Salt → P.BindTable)
    (hH : ∀ (salt : P.Salt) (p : P.Packet), p.1 ≠ salt → H salt p = (st.tables sid).bind p) :
    SumSqBound (fun salt => (xorGate (answer L (withBind st sid (H salt))) :
      Matrix (Word (a+b)) (Word (a+b)) ℂ) -
      (xorGate (answer L st) : Matrix (Word (a+b)) (Word (a+b)) ℂ)) 2 :=
  globalBindEnergy L sid _ _ (fun salt => answer_withBind_off_slice L st sid salt (H salt) (hH salt))

/-- The shadow table used by the checked local receiver opening hybrid gives
the same energy bound under the global public layout. -/
theorem openingShadowEnergy (L : Layout P Sid a b) (st : State P Sid) (sid : Sid) (U : P.BindTable) :
    SumSqBound (fun salt => (xorGate (answer L (withBind st sid
      (Receiver.Bind.gateA (st.tables sid).bind U salt))) : Matrix (Word (a+b)) (Word (a+b)) ℂ) -
      (xorGate (answer L st) : Matrix (Word (a+b)) (Word (a+b)) ℂ)) 2 :=
  programmableSaltEnergy L st sid _ fun salt p h =>
    Receiver.Bind.gateA_of_not_mem _ _ salt p (fun hm => h (Receiver.Bind.mem_saltSlice.mp hm))

/-- Point programming at the eventual F4 packet is supported on the same
slice. The packet and digest may vary with the salt. -/
theorem pointWriteEnergy (L : Layout P Sid a b) (st : State P Sid) (sid : Sid)
    (packet : P.Salt → P.Packet) (digest : P.Salt → BitVec P.wb) (hp : ∀ salt, (packet salt).1 = salt) :
    SumSqBound (fun salt => (xorGate (answer L (withBind st sid
      (Function.update (st.tables sid).bind (packet salt) (digest salt)))) :
      Matrix (Word (a+b)) (Word (a+b)) ℂ) -
      (xorGate (answer L st) : Matrix (Word (a+b)) (Word (a+b)) ℂ)) 2 := by
  apply programmableSaltEnergy
  intro salt p h
  have hne : p ≠ packet salt := fun e => h (e ▸ hp salt)
  exact Function.update_of_ne hne _ _

/-- In the fresh-session branch the actual trusted install changes the public
gate only through the single authorized packet-digest update. -/
theorem installFresh_receiver_answer (L : Layout P Sid a b) (st : State P Sid) (sid : Sid)
    (packet : P.Packet) (digest : BitVec P.wb)
    (fresh : st.registered sid = none) (unused : st.spent sid = false) :
    answer L (installFresh st sid (.receiver packet digest)).2 =
      answer L (withBind st sid (Function.update (st.tables sid).bind packet digest)) := by
  simp [installFresh_success st sid (.receiver packet digest) fresh unused, program, register,
    fresh, unused, Batch.role, Batch.apply, withBind]
  rfl

theorem freshInstallEnergy (L : Layout P Sid a b) (st : State P Sid) (sid : Sid)
    (packet : P.Salt → P.Packet) (digest : P.Salt → BitVec P.wb) (hp : ∀ salt, (packet salt).1 = salt)
    (fresh : st.registered sid = none) (unused : st.spent sid = false) :
    SumSqBound (fun salt => (xorGate (answer L (installFresh st sid (.receiver (packet salt) (digest salt))).2) :
      Matrix (Word (a+b)) (Word (a+b)) ℂ) -
      (xorGate (answer L st) : Matrix (Word (a+b)) (Word (a+b)) ℂ)) 2 := by
  simpa only [installFresh_receiver_answer L st sid _ _ fresh unused] using
    pointWriteEnergy L st sid packet digest hp

section Flight

open Compact

variable [Nonempty P.Table] [Nonempty P.Offset]

/-- Arbitrary table replies to the existing finite-read program preserve the
packet salt. The check does not assume a deterministic implementation of the reads. -/
theorem readReceiverF4_salt {V α : Type}
    (encS : ProbComp P.EncCoins) (r : P.Row → P.L) (salt : P.Salt) (coins : Receiver.Glue.RCoin P)
    (f1 : P.Flight1) (seed : P.Seed) (opposite : P.Check → ZMod 2)
    (k : P.Flight4 → P.Salt → ProbOracleComp (ROPorts P V) α) :
    (readReceiverF4 encS r salt coins f1 seed opposite >>= fun f4 => k f4 f4.1.1) =
      (readReceiverF4 encS r salt coins f1 seed opposite >>= fun f4 => k f4 salt) := by
  simp only [readReceiverF4, readEval, bind_assoc, pure_bind]
  rfl

/-- The actual simulator samples its private salt and the digest advertised
in F2 from independent uniform laws. -/
theorem controller_init_salt_digest [Nonempty P.Salt] [Nonempty P.OutSalt]
    (encS : ProbComp P.EncCoins) :
    ((ReceiverCore.controller encS).init.eval).map (fun m => (m.η,m.h)) = (do
      let salt ← (ProbComp.uniform P.Salt).eval
      let digest ← (ProbComp.uniform (BitVec P.wb)).eval
      pure (salt,digest)) := by
  simp only [ReceiverCore.controller, ProbComp.eval_bind, ProbComp.eval_pure,
    PMF.map_bind, PMF.pure_map, PMF.bind_const]
  rfl

end Flight

end EchoOT.BatchOT.Global.ReceiverSaltBound
