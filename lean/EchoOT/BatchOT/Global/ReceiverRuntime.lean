import EchoOT.BatchOT.Global.ReceiverWriteSource
import EchoOT.BatchOT.Global.ReceiverBasisRead
import EchoOT.BatchOT.Global.ReceiverSimPacket

/-! # Runtime receiver simulator with shared setup reads and normal scheduling -/

noncomputable section
namespace EchoOT.BatchOT.Global.ReceiverRuntime

open Cslib Cslib.Quantum Cslib.Crypto.Protocols.UC Cslib.Crypto.Protocols.UC.Quantum
open EchoOT.BatchOTq Compact Programmable SessionRouting
open EchoOT.BatchOTq.Receiver.Sim (FQ FRep)
open GlobalLayout

variable {P : Params} {Sid : Type} [Session Sid] [DecidableEq Sid]

inductive Schedule (P : Params)
  | deliver (i : Fin 2)
  | inject (i : Fin 2) (m : FS.Message P)
  | read (i : Fin 2)

structure Memory (P : Params) where
  core : ReceiverCore.Memory P
  inbox : Option (FS.Message P) := none

abbrev Reg (P : Params) (Sid : Type) [Session Sid] := Fin (addressBits P Sid + answerBits P)
abbrev W (P : Params) (Sid : Type) [Session Sid] := Reg P Sid ⊕ Empty

abbrev NetworkL (P : Params) := Sum.elim (LP P) (fun _ : ReceiverWrite.Back P => Empty)
abbrev NetworkSpec (P : Params) :=
  netSpec (RoutedNetQ 2 (BatchInput P) (ReceiverWrite.Back P))
    (RoutedNetR (OTOutput P.Output) ReceiverWrite.Reply)

abbrev RuntimeSpec (P : Params) (Sid : Type) [Session Sid] :=
  QPorts (W P Sid) (Sum.elim (NetworkL P) (PublicLend (addressBits P Sid) (answerBits P)))
    (NetworkSpec P ⊕ₒ PublicSpec)

abbrev Runtime (P : Params) (Sid : Type) [Session Sid] := ProbOracleComp (RuntimeSpec P Sid)

def readNative (sid : Sid) (h : HashPort) (x : Word (h.inputBits P)) :
    Runtime P Sid (Word (h.outputBits P)) :=
  ReceiverBasisRead.nativeWord (Sid := Sid) h <$>
    ReceiverBasisRead.readPublic (OtherL := NetworkL P) (OtherSpec := NetworkSpec P)
      (Function.Embedding.inl : Reg P Sid ↪ W P Sid) (encode sid h x)

def callNet (q : RoutedNetQ 2 (BatchInput P) (ReceiverWrite.Back P)) :
    Runtime P Sid (RoutedNetR (OTOutput P.Output) ReceiverWrite.Reply) :=
  match q with
  | .inl ⟨i,x⟩ => by
      cases x with
      | send m =>
        exact ProbOracleComp.query (spec := RuntimeSpec P Sid) (.inr ⟨.inl (.inl ⟨i,.send m⟩),(Function.Embedding.ofIsEmpty : Empty ↪ W P Sid)⟩)
      | choose b =>
        exact ProbOracleComp.query (spec := RuntimeSpec P Sid) (.inr ⟨.inl (.inl ⟨i,.choose b⟩),(Function.Embedding.ofIsEmpty : Empty ↪ W P Sid)⟩)
      | query =>
        exact ProbOracleComp.query (spec := RuntimeSpec P Sid) (.inr ⟨.inl (.inl ⟨i,.query⟩),(Function.Embedding.ofIsEmpty : Empty ↪ W P Sid)⟩)
  | .inr b => ProbOracleComp.query (spec := RuntimeSpec P Sid) (.inr ⟨.inl (.inr b),(Function.Embedding.ofIsEmpty : Empty ↪ W P Sid)⟩)

def callIdeal (q : FQ P) : Runtime P Sid (FRep P) := do
  let r ← callNet (P := P) (Sid := Sid) (q.map id Sum.inl)
  return match r with
    | .inl out => .inl out
    | .inr (.inl out) => .inr out
    | .inr (.inr _) => .inl none

def install (req : ReceiverWrite.RequestWrite P) : Runtime P Sid Bool := do
  let r ← callNet (P := P) (Sid := Sid) (.inr (.inr req))
  return match r with
    | .inr (.inr ok) => ok
    | _ => false

variable [Nonempty P.Table] [Nonempty P.Seed] [Nonempty P.Offset]

def readMain (sid : Sid) (x : P.Addr) : Runtime P Sid (P.Val x) := do
  let y ← readNative sid .main (code P.Addr x)
  return (Function.partialInv (mainEnc P x) y).getD (Classical.choice ‹Nonempty P.Table› x)

def readBind (sid : Sid) (x : P.Packet) : Runtime P Sid (BitVec P.wb) :=
  (bitVecEquiv P.wb).symm <$> readNative sid .bind (code P.Packet x)

def readFirst (sid : Sid) (x : P.Flight1) : Runtime P Sid (BitVec P.wb) :=
  (bitVecEquiv P.wb).symm <$> readNative sid .first (code P.Flight1 x)

def readChallenge (sid : Sid) (x : FS.Digests P) : Runtime P Sid P.Seed := do
  let y ← readNative sid .challenge (code (FS.Digests P) x)
  return (decode P.Seed y).getD (Classical.choice ‹Nonempty P.Seed›)

/-- An instruction lending an empty core register has zero coherent query wires. -/
theorem borrow_empty_width {k : ℕ} (e : Fin k ↪ Empty) : k = 0 := by
  by_contra h
  exact (e ⟨0,Nat.pos_of_ne_zero h⟩).elim

omit [Nonempty P.Table] [Nonempty P.Seed] [Nonempty P.Offset] in
/-- Both coherent query branches in this core interpreter are zero-wire cases. -/
theorem core_main_empty (e : Fin (bits P.Addr + P.w) ↪ Empty) :
    bits P.Addr + P.w = 0 := borrow_empty_width e

omit [Nonempty P.Table] [Nonempty P.Seed] [Nonempty P.Offset] in
theorem core_bind_empty (e : Fin (bits P.Packet + P.wb) ↪ Empty) :
    bits P.Packet + P.wb = 0 := borrow_empty_width e

open RoutedOracle in
/-- The sender-side core is interpreted with no native-oracle wires. Its
classical reads use the same global setup as the environment. -/
def coreInterpret (sid : Sid) :
    (q : QOp Empty ⊕ (Σ g, ReceiverCore.Lend P g ↪ Empty)) →
      Runtime P Sid (ReceiverCore.Ports P Empty q)
  | .inl op => ProbOracleComp.query (spec := RuntimeSpec P Sid) (.inl (op.map Function.Embedding.ofIsEmpty))
  | .inr ⟨.inl q,_⟩ => callIdeal q
  | .inr ⟨.inr (.inl (.read x)),_⟩ => readMain sid x
  | .inr ⟨.inr (.inr (.read x)),_⟩ => readBind sid x
  | .inr ⟨.inr (.inl (.query _)),_⟩ => pure ()
  | .inr ⟨.inr (.inr (.query _)),_⟩ => pure ()

private def send (sid : Sid) (encS : ProbComp P.EncCoins)
    (mem : ReceiverCore.Memory P) (m : Flight P) : Runtime P Sid (NetR P × ReceiverCore.Memory P) :=
  ProbOracleComp.simulate (coreInterpret sid) (ReceiverCore.send encS {mem with rOut := some m} m)

/-- F1, the two FS reads, and F3 share one activation. On success the complete
native F4 response is published and retained after the trusted installation. -/
def process (sid : Sid) (encS : ProbComp P.EncCoins)
    (mem : ReceiverCore.Memory P) (m : FS.Message P) :
    Runtime P Sid (Option (FS.Message P) × ReceiverCore.Memory P) := do
  let (r,afterF1) ← send sid encS mem (FS.ReceiverExchange.encode m)
  match m,r with
  | .keys K, some (.f2 h) =>
    let d ← readFirst sid K
    let ρ ← readChallenge sid (d,h)
    let (reply,afterF3) ← send sid encS afterF1 (.f3 ρ)
    ReceiverWriteSource.installThenRelease install
      (fun r s => pure (r.bind FS.ReceiverExchange.decode,s))
      (fun s => pure (none,s)) mem reply afterF3
  | _,_ => pure (r.bind FS.ReceiverExchange.decode,afterF1)

def step (sid : Sid) (encS : ProbComp P.EncCoins) :
    Schedule P → Memory P → Runtime P Sid (Option (FS.Message P) × Memory P)
  | .deliver i,s =>
    if i = 0 then match s.inbox with
      | none => pure (none,s)
      | some m => Prod.map id (fun core => {s with core := core}) <$> process sid encS s.core m
    else pure (none,s)
  | .inject i m,s =>
    if i = 1 then Prod.map id (fun core => ⟨core,some m⟩) <$> process sid encS s.core m
    else pure (none,s)
  | .read i,s =>
    pure ((if i = 0 then s.core.out.bind FS.ReceiverExchange.decode else s.inbox),s)

omit [DecidableEq Sid] in
/-- The first eligible runtime response reads all its inputs through the shared
setup, programs its computed packet, and retains the exact native F4 state. -/
theorem process_keys (sid : Sid) (encS : ProbComp P.EncCoins)
    (mem : ReceiverCore.Memory P) (K : P.Flight1) (phase : mem.phase = .wait1) :
    process sid encS mem (.keys K) = (do
      let d ← readFirst sid K
      let ρ ← readChallenge sid (d,mem.h)
      let opposite ← ProbOracleComp.sample (ProbComp.uniform (P.Check → ZMod 2))
      let f4 ← ProbOracleComp.simulate (coreInterpret sid)
        (ProbOracleComp.simulate ReceiverCore.oracle (readReceiverF4 encS mem.r mem.η mem.ξ K ρ opposite))
      let ok ← install (f4.1,mem.h)
      let pre := {mem with phase := .wait3 K, out := some (.f2 mem.h), rOut := some (.f3 ρ)}
      return if ok then (some (.response f4),ReceiverWriteSource.afterF4 pre f4) else (none,mem)) := by
  unfold process send
  rw [show FS.ReceiverExchange.encode (.keys K) = .f1 K from rfl]
  rw [ReceiverWriteSource.send_wait1 encS {mem with rOut := some (.f1 K)} K phase]
  simp only [ProbOracleComp.simulate_pure,pure_bind]
  apply bind_congr
  intro d
  apply bind_congr
  intro ρ
  let pre := {mem with phase := .wait3 K, out := some (.f2 mem.h), rOut := some (.f3 ρ)}
  erw [ReceiverWriteSource.send_wait3 encS pre K ρ rfl]
  simp only [ProbOracleComp.simulate_bind, ProbOracleComp.simulate_sample, ProbOracleComp.simulate_pure,
    bind_assoc, pure_bind, ReceiverWriteSource.installThenRelease, ReceiverWriteSource.afterF4_pendingWrite]
  apply bind_congr
  intro opposite
  apply bind_congr
  intro f4
  apply bind_congr
  intro ok
  cases ok <;> rfl

omit [DecidableEq Sid] in
/-- Once the sender-side core has processed keys, repeated key injections have
no response and make no global oracle calls. -/
theorem process_repeat_keys (sid : Sid) (encS : ProbComp P.EncCoins)
    (mem : ReceiverCore.Memory P) (K : P.Flight1) (phase : mem.phase ≠ .wait1) :
    process sid encS mem (.keys K) = pure (none,{mem with rOut := some (.f1 K)}) := by
  cases h : mem.phase <;> simp [process,send,FS.ReceiverExchange.encode,ReceiverCore.send,h] at phase ⊢

/-- Replace only the native simulator's hidden packet salt. -/
def withSalt (s : Memory P) (η : P.Salt) : Memory P := {s with core := {s.core with η := η}}

private def keysOf : FS.Message P → Option P.Flight1
  | .keys K => some K
  | _ => none

/-- Before F1, only delivery of already queued keys or a receiver key injection
can trigger setup reads and the eventual atomic packet write. -/
def triggerKeys : Schedule P → Memory P → Option P.Flight1
  | .deliver i,s => if i = 0 then s.inbox.bind keysOf else none
  | .inject i m,_ => if i = 1 then keysOf m else none
  | .read _,_ => none

private def note (s : Memory P) (m : FS.Message P) : Memory P :=
  {s with core := {s.core with rOut := some (FS.ReceiverExchange.encode m)}}

/-- Exact pure step before the first effective keys activation. -/
def quietStep : Schedule P → Memory P → Option (FS.Message P) × Memory P
  | .deliver i,s => (none, if i = 0 then s.inbox.elim s (note s) else s)
  | .inject i m,s => (none, if i = 1 then {note s m with inbox := some m} else s)
  | .read i,s => ((if i = 0 then s.core.out.bind FS.ReceiverExchange.decode else s.inbox),s)

omit [Nonempty P.Table] [Nonempty P.Seed] [Nonempty P.Offset] in
@[simp] theorem triggerKeys_withSalt (q : Schedule P) (s : Memory P) (η : P.Salt) :
    triggerKeys q (withSalt s η) = triggerKeys q s := by
  cases q <;> rfl

omit [Nonempty P.Table] [Nonempty P.Seed] [Nonempty P.Offset] in
theorem quietStep_withSalt (q : Schedule P) (s : Memory P) (η : P.Salt) :
    quietStep q (withSalt s η) = Prod.map id (withSalt · η) (quietStep q s) := by
  cases q with
  | deliver i => by_cases hi : i = 0 <;> cases h : s.inbox <;> simp [quietStep,withSalt,note,hi,h]
  | inject i m => by_cases hi : i = 1 <;> simp [quietStep,withSalt,note,hi]
  | read i => rfl

omit [Nonempty P.Table] [Nonempty P.Seed] [Nonempty P.Offset] in
theorem quietStep_phase (q : Schedule P) (s : Memory P) (phase : s.core.phase = .wait1) :
    (quietStep q s).2.core.phase = .wait1 := by
  cases q with
  | deliver i => by_cases hi : i = 0 <;> cases h : s.inbox <;> simp [quietStep,note,hi,h,phase]
  | inject i m => by_cases hi : i = 1 <;> simp [quietStep,note,hi,phase]
  | read i => exact phase

omit [DecidableEq Sid] in
private theorem process_notKeys (sid : Sid) (encS : ProbComp P.EncCoins)
    (s : Memory P) (m : FS.Message P) (phase : s.core.phase = .wait1) (notKeys : keysOf m = none) :
    process sid encS s.core m = pure (none,(note s m).core) := by
  cases m <;> simp [keysOf] at notKeys
  all_goals simp [process,send,note,FS.ReceiverExchange.encode,ReceiverCore.send,phase]

omit [DecidableEq Sid] in
/-- The actual native handlers for reads, idle deliveries, and non-key
messages perform exactly their salt-blind pretrigger step. -/
theorem step_quiet (sid : Sid) (encS : ProbComp P.EncCoins)
    (q : Schedule P) (s : Memory P) (phase : s.core.phase = .wait1)
    (quiet : triggerKeys q s = none) :
    step sid encS q s = pure (quietStep q s) := by
  cases q with
  | deliver i =>
    by_cases hi : i = 0
    · cases h : s.inbox with
      | none => simp [step,quietStep,hi,h]
      | some m =>
        have hn : keysOf m = none := by simpa [triggerKeys,hi,h] using quiet
        simp [step,quietStep,hi,h,process_notKeys sid encS s m phase hn,note]
    · simp [step,quietStep,hi]
  | inject i m =>
    by_cases hi : i = 1
    · have hn : keysOf m = none := by simpa [triggerKeys,hi] using quiet
      simp [step,quietStep,hi,process_notKeys sid encS s m phase hn,note]
    · simp [step,quietStep,hi]
  | read i => rfl

variable [Nonempty P.Salt] [Nonempty P.OutSalt]

/-- A native global receiver simulator. Core initialization privately samples the
salt, digest and row coins. The F3 activation itself samples the opposite tags. -/
def simulator (sid : Sid) (encS : ProbComp P.EncCoins) :
    QGlobalExecAdversary 2 (BatchInput P) (OTOutput P.Output) (ReceiverWrite.Back P)
      ReceiverWrite.Reply (Schedule P) (Option (FS.Message P))
      (fun _ => PublicLend (addressBits P Sid) (answerBits P)) PublicSpec (fun _ => LP P)
      (ReceiverWrite.ClassicalL (ReceiverWrite.Back P)) (ReceiverWrite.ClassicalL (Schedule P)) where
  Reg _ := Reg P Sid
  machine _ _ := {
    State := Memory P
    init := (fun core => ⟨core,none⟩) <$> (ReceiverCore.controller encS).init
    handle := step sid encS }

def execution (sid : Sid) (encS : ProbComp P.EncCoins)
    (Z : QGlobalEnvironment 2 (BatchInput P) (OTOutput P.Output)
      (Schedule P) (Option (FS.Message P))
      (fun _ => PublicLend (addressBits P Sid) (answerBits P)) PublicSpec (fun _ => LP P)
      (ReceiverWrite.ClassicalL (Schedule P))) (κ : ℕ) (z : List Bool) : PMF Bool :=
  SetupPorts.exec (canonicalSetup P Sid) (ReceiverWrite.endpoint (addressBits P Sid) (answerBits P) sid)
    (simulator sid encS) {1} Z κ z

omit [Session Sid] [DecidableEq Sid] [Nonempty P.Seed] in
/-- The native initializer has an independent uniform salt even when its
entire remaining memory is retained for an arbitrary continuation. -/
theorem privateInit_resalt (encS : ProbComp P.EncCoins) {α : Type} (k : Memory P → PMF α) :
    (((fun core => (⟨core,none⟩ : Memory P)) <$> (ReceiverCore.controller encS).init).eval).bind k =
      (((fun core => (⟨core,none⟩ : Memory P)) <$> (ReceiverCore.controller encS).init).eval).bind
        fun s => (Cslib.Probability.PMF.uniformOfFintype P.Salt).bind fun η => k (withSalt s η) := by
  conv_lhs => erw [ProbComp.eval_map,PMF.bind_map]
  conv_rhs => erw [ProbComp.eval_map,PMF.bind_map]
  exact ReceiverSimPacket.init_resalt encS (fun m => k ⟨m,none⟩)

end EchoOT.BatchOT.Global.ReceiverRuntime
