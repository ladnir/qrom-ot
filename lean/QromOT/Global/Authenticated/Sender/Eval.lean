import QromOT.Efficiency.Execution.ReadOrder
import QromOT.Global.Authenticated.Sender.Runtime
import QromOT.Global.Sender.RecvLaw

/-! Closed native simulator activations with an arbitrary effective setup bank. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1500000
namespace QromOT.BatchOT.Global.AuthSender

open Cslib Cslib.Quantum Cslib.Crypto.Protocols.UC Cslib.Crypto.Protocols.UC.Quantum
open Cslib.Crypto.Protocols.UC.ProgrammableRO (Position)
open QromOT.BatchOTq Compact Programmable GlobalLayout CorruptSender AuthenticatedLayout
open SenderRuntime (Runtime Memory)
open ReceiverRuntime (Schedule)
open AuthenticatedForward (SetupState StockReg)
open SessionRouting (Word)
open ReceiverBasisRead (portAnswer_main_decode portAnswer_first_decode portAnswer_challenge_decode
  portAnswer_bind_decode)

variable {P : Params} {Sid V Ref : Type} [Session Sid] [DecidableEq Sid]
  [Wires V] [Fintype Ref] [DecidableEq Ref] [Nonempty P.Table] [Nonempty P.Seed]
local notation "size" => addressBits P Sid + answerBits P
abbrev OuterDevice := DeviceState (Wires.card V) Ref Unit
abbrev Device (P : Params) (Sid : Type) [Session Sid] (V Ref : Type) [Wires V]
    [Fintype Ref] [DecidableEq Ref] :=
  DeviceState (Wires.card V + (addressBits P Sid + answerBits P)) Ref Unit

def eval {α : Type} (s : Sid) (k : ℕ) (e : Empty ↪ V) (p : Runtime P Sid α)
    (ot : BatchState P) (g : SetupState P Sid) (ρ : Device P Sid V Ref) :
    PMF ((α × BatchState P × SetupState P Sid) × Device P Sid V Ref) :=
  ProbOracleComp.runWith (closedHandler (V ⊕ StockReg P Sid))
    (host s k e (ProbOracleComp.simulate (redirect s {0}) p) ot g) ρ

theorem eval_pure {α : Type} (s : Sid) (k : ℕ) (e : Empty ↪ V) (x : α)
    (ot : BatchState P) (g : SetupState P Sid) (ρ : Device P Sid V Ref) :
    eval s k e (pure x) ot g ρ = PMF.pure ((x,ot,g),ρ) := by
  rw [eval, ProbOracleComp.simulate_pure, host_pure, ProbOracleComp.runWith_pure]

theorem eval_sample {α : Type} (s : Sid) (k : ℕ) (e : Empty ↪ V) (p : ProbComp α)
    (ot : BatchState P) (g : SetupState P Sid) (ρ : Device P Sid V Ref) :
    eval s k e (ProbOracleComp.sample p) ot g ρ = p.eval.map (fun x => ((x,ot,g),ρ)) := by
  rw [eval, ProbOracleComp.simulate_sample, host_sample, ProbOracleComp.runWith_map,
    ProbOracleComp.runWith_sample, PMF.map_comp]
  rfl

theorem eval_bind {α β : Type} (s : Sid) (k : ℕ) (e : Empty ↪ V)
    (p : Runtime P Sid α) (next : α → Runtime P Sid β)
    (ot : BatchState P) (g : SetupState P Sid) (ρ : Device P Sid V Ref) :
    eval s k e (p >>= next) ot g ρ =
      (eval s k e p ot g ρ).bind (fun ((x,ot',g'),ρ') => eval s k e (next x) ot' g' ρ') := by
  simp only [eval, ProbOracleComp.simulate_bind, host_bind, ProbOracleComp.runWith_bind]

theorem eval_map {α β : Type} (s : Sid) (k : ℕ) (e : Empty ↪ V)
    (f : α → β) (p : Runtime P Sid α)
    (ot : BatchState P) (g : SetupState P Sid) (ρ : Device P Sid V Ref) :
    eval s k e (f <$> p) ot g ρ =
      (eval s k e p ot g ρ).map (fun ((x,ot',g'),ρ') => ((f x,ot',g'),ρ')) := by
  simp only [eval, ProbOracleComp.simulate_map, host_map, ProbOracleComp.runWith_map]
  rfl

theorem eval_read (s : Sid) (k : ℕ) (e : Empty ↪ V) (h : HashPort)
    (x : Word (h.inputBits P)) (ot : BatchState P) (g : SetupState P Sid)
    (ρ : OuterDevice (V := V) (Ref := Ref)) :
    eval s k e (SenderRuntime.readNative s h x) ot g (zeroExtend ρ size) =
      PMF.pure ((portAnswer (unpack g.lookup s) h x,ot,g), zeroExtend ρ size) := by
  rw [eval, redirect_read]
  exact closed_read s k e h x ot g ρ

theorem eval_ideal (s : Sid) (k : ℕ) (e : Empty ↪ V) (q : Receiver.Sim.FQ P)
    (ot : BatchState P) (g : SetupState P Sid) (ρ : Device P Sid V Ref) :
    eval s k e (SenderRuntime.callIdeal (Sid := Sid) q) ot g ρ =
      let r := SenderIdealHost.idealStep q ot
      PMF.pure ((r.1, r.2, g), ρ) := by
  rw [eval, redirect_callIdeal, host_callIdeal, ProbOracleComp.runWith_pure]
  rcases q with ⟨i, x⟩ | q
  · rcases fin_two_cases i with rfl | rfl <;> rfl
  · rfl

theorem eval_install (s : Sid) (k : ℕ) (e : Empty ↪ V) (f : P.Flight1)
    (z : P.Row → ZMod 2 → P.Pad) (K : P.Row → ZMod 2 → P.Key)
    (ot : BatchState P) (g : SetupState P Sid) (ρ : Device P Sid V Ref) :
    let post := (g.program (.component (⟨s, none⟩ : Position Sid 2)) (write f z K)).2
    eval s k e (SenderRuntime.install (Sid := Sid) (.sender f z K)) ot g ρ =
      PMF.pure ((true, ot, post), ρ) := by
  rw [eval, redirect_install, (host_sender_install s k e f z K ot g).1, ProbOracleComp.runWith_pure]

theorem eval_main (s : Sid) (k : ℕ) (e : Empty ↪ V)
    (x : P.Addr) (ot : BatchState P) (g : SetupState P Sid) (ρ : OuterDevice (V := V) (Ref := Ref)) :
    eval s k e (SenderRuntime.readMain s x) ot g (zeroExtend ρ size) =
      PMF.pure (((unpack g.lookup s).main x,ot,g),zeroExtend ρ size) := by
  unfold SenderRuntime.readMain
  erw [eval_bind, eval_read s k e .main (code P.Addr x) ot g ρ, PMF.pure_bind]
  dsimp only
  rw [eval_pure, portAnswer_main_decode]
  rfl

theorem eval_firstDigest (s : Sid) (k : ℕ) (e : Empty ↪ V)
    (x : P.Flight1) (ot : BatchState P) (g : SetupState P Sid) (ρ : OuterDevice (V := V) (Ref := Ref)) :
    eval s k e (SenderRuntime.readFirst s x) ot g (zeroExtend ρ size) =
      PMF.pure (((unpack g.lookup s).first x,ot,g),zeroExtend ρ size) := by
  unfold SenderRuntime.readFirst
  erw [eval_map, eval_read s k e .first (code P.Flight1 x) ot g ρ, PMF.pure_map]
  dsimp only
  rw [portAnswer_first_decode]

theorem eval_challenge (s : Sid) (k : ℕ) (e : Empty ↪ V)
    (x : FS.Digests P) (ot : BatchState P) (g : SetupState P Sid) (ρ : OuterDevice (V := V) (Ref := Ref)) :
    eval s k e (SenderRuntime.readChallenge s x) ot g (zeroExtend ρ size) =
      PMF.pure (((unpack g.lookup s).challenge x,ot,g),zeroExtend ρ size) := by
  unfold SenderRuntime.readChallenge
  erw [eval_bind, eval_read s k e .challenge (code (FS.Digests P) x) ot g ρ, PMF.pure_bind]
  dsimp only
  rw [eval_pure, portAnswer_challenge_decode]
  rfl

theorem eval_bindDigest (s : Sid) (k : ℕ) (e : Empty ↪ V) (ot : BatchState P)
    (g : SetupState P Sid) (ρ : OuterDevice (V := V) (Ref := Ref)) (p : P.Packet) :
    eval s k e (SenderRuntime.readBind s p) ot g (zeroExtend ρ size) =
      PMF.pure (((unpack g.lookup s).bind p,ot,g),zeroExtend ρ size) := by
  unfold SenderRuntime.readBind
  erw [eval_map, eval_read s k e .bind (code P.Packet p) ot g ρ, PMF.pure_map]
  dsimp only
  rw [portAnswer_bind_decode]

def runReads {α : Type} (sid : Sid) (Y : ProbOracleComp (ROPorts P Empty) α) : Runtime P Sid α :=
  ProbOracleComp.simulate (SenderRuntime.interpret sid) (ProbOracleComp.simulate (FS.KeyMemory.core (fun _ => none)) Y)

omit [DecidableEq Sid] in
private theorem runReads_main (sid : Sid) (x : P.Addr) :
    runReads sid (QromOT.BatchOTq.readMain x) = SenderRuntime.readMain sid x := by
  unfold runReads QromOT.BatchOTq.readMain
  erw [ProbOracleComp.simulate_query]
  change ProbOracleComp.simulate (SenderRuntime.interpret (P := P) sid)
    (ProbOracleComp.query (spec := FS.KeyMemory.FourPorts P Empty)
      (.inr ⟨.inl (.inl (.read x)),(Function.Embedding.ofIsEmpty : Empty ↪ Empty)⟩)) = _
  erw [ProbOracleComp.simulate_query]
  rfl


theorem runReads_list (sid : Sid) (κ : ℕ) (e : Empty ↪ V)
    (l : List P.Addr) (T₀ : P.Table) (ot : BatchState P) (g : SetupState P Sid) (ρ : OuterDevice (V := V) (Ref := Ref)) :
    eval sid κ e (runReads sid (readList l T₀)) ot g (zeroExtend ρ size) =
      PMF.pure ((overlay l (unpack g.lookup sid).main T₀,ot,g),zeroExtend ρ size) := by
  induction l generalizing T₀ with
  | nil =>
    simp only [runReads,readList,ProbOracleComp.simulate_pure,eval_pure]
    have h : overlay [] (unpack g.lookup sid).main T₀ = T₀ := by funext a; simp [overlay]
    rw [h]
  | cons a l ih =>
    have h : runReads sid (readList (a :: l) T₀) = (do
      let v ← runReads sid (QromOT.BatchOTq.readMain a)
      runReads sid (readList l (Function.update T₀ a v))) := by
      simp only [runReads,readList,ProbOracleComp.simulate_bind]
    rw [h,eval_bind,runReads_main,eval_main,PMF.pure_bind]
    dsimp only
    rw [ih]
    have hh : overlay l (unpack g.lookup sid).main (Function.update T₀ a ((unpack g.lookup sid).main a)) =
        overlay (a :: l) (unpack g.lookup sid).main T₀ := by
      funext b
      by_cases hb : b ∈ l
      · simp [overlay,hb]
      · by_cases hba : b = a
        · subst b
          simp [overlay,hb]
        · simp [overlay,hb,hba]
    rw [hh]


theorem runReads_two {α : Type} (sid : Sid) (κ : ℕ) (e : Empty ↪ V)
    (T₀ : P.Table) (S₁ : Finset P.Addr) (S₂ : P.Table → Finset P.Addr) (f : P.Table → α)
    (ot : BatchState P) (g : SetupState P Sid) (ρ : OuterDevice (V := V) (Ref := Ref)) :
    let T₁ := overlay S₁.toList (unpack g.lookup sid).main T₀
    let T₂ := overlay (S₂ T₁).toList (unpack g.lookup sid).main T₁
    eval sid κ e (runReads sid (readEval T₀ S₁ S₂ f)) ot g (zeroExtend ρ size) =
      PMF.pure ((f T₂,ot,g),zeroExtend ρ size) := by
  dsimp only
  have h : runReads sid (readEval T₀ S₁ S₂ f) = (do
      let T₁ ← runReads sid (readList (readOrder S₁) T₀)
      let T₂ ← runReads sid (readList (readOrder (S₂ T₁)) T₁)
      pure (f T₂)) := by
    simp only [runReads,readEval,readSet,ProbOracleComp.simulate_bind,ProbOracleComp.simulate_pure]
  rw [h,eval_bind,runReads_list,PMF.pure_bind,overlay_readOrder]
  dsimp only
  rw [eval_bind,runReads_list,PMF.pure_bind,overlay_readOrder]
  dsimp only
  rw [eval_pure]

theorem reads {α : Type} (sid : Sid) (κ : ℕ) (e : Empty ↪ V) (ot : BatchState P)
    (g : SetupState P Sid) (ρ : OuterDevice (V := V) (Ref := Ref)) (dflt : P.Table)
    (A : Finset P.Addr) (B : P.Table → Finset P.Addr) (f : P.Table → α) (y : α)
    (h : (SenderDecisionReads.model (unpack g.lookup sid)).runFrom (readEval dflt A B f) () = pure (y,())) :
    eval sid κ e (runReads sid (readEval dflt A B f)) ot g (zeroExtend ρ size) =
      PMF.pure ((y,ot,g),zeroExtend ρ size) := by
  rw [runReads_two]
  unfold readEval at h
  erw [Machine.runFrom_bind,runFrom_readSet (SenderDecisionReads.answers (unpack g.lookup sid)),pure_bind,
    Machine.runFrom_bind,runFrom_readSet (SenderDecisionReads.answers (unpack g.lookup sid)),pure_bind,Machine.runFrom_pure] at h
  injection h with v
  exact congrArg (fun z => PMF.pure ((z,ot,g),zeroExtend ρ size)) (congrArg Prod.fst v)

theorem setupKeys_eval (sid : Sid) (κ : ℕ) (e : Empty ↪ V) (ot : BatchState P)
    (g : SetupState P Sid) (ρ : OuterDevice (V := V) (Ref := Ref)) (k : P.Row × ZMod 2 → P.KeyCoins) :
    eval sid κ e (SenderRuntime.setupKeys sid k) ot g (zeroExtend ρ size) =
      PMF.pure ((Sender.SimS.honestKeys (unpack g.lookup sid).main k,ot,g),zeroExtend ρ size) := by
  apply reads
  apply runFrom_readEval (SenderDecisionReads.answers (unpack g.lookup sid))
  · intros; rfl
  · intro T' h₁ _
    funext i a
    exact congrArg (fun r => P.pubKey r (k (i,a))) (h₁ _ (Finset.mem_image_of_mem _ (Finset.mem_univ i)))

theorem data_eval (sid : Sid) (κ : ℕ) (e : Empty ↪ V) (ot : BatchState P)
    (g : SetupState P Sid) (ρ : OuterDevice (V := V) (Ref := Ref)) (cfg : SimConfig P) (seed : P.Seed)
    (k : P.Row → ZMod 2 → P.KeyCoins) (f : P.Flight4) (b : P.Row → ZMod 2) (ab : P.OutSeed) :
    eval sid κ e (ProbOracleComp.simulate (SenderRuntime.interpret sid)
      (FS.SenderReads.data (fun _ => none) cfg seed k f b ab)) ot g (zeroExtend ρ size) =
      PMF.pure ((decisionData cfg ((unpack g.lookup sid).main.viewAt f.1.1 seed) k f b ab,ot,g),zeroExtend ρ size) := by
  apply reads
  exact runFrom_readDecision (SenderDecisionReads.answers (unpack g.lookup sid)) _ cfg seed k f b ab

theorem payload_eval (sid : Sid) (κ : ℕ) (e : Empty ↪ V) (ot : BatchState P)
    (g : SetupState P Sid) (ρ : OuterDevice (V := V) (Ref := Ref)) (fin : Sender.SimFin P) (Y : P.Flight6) :
    eval sid κ e (ProbOracleComp.simulate (SenderRuntime.interpret sid)
      (FS.SenderReads.payloadQ (fun _ => none) fin Y)) ot g (zeroExtend ρ size) =
      PMF.pure ((simPairs ((unpack g.lookup sid).main.out Y.1) fin.D fin.ystar fin.u Y.2,ot,g),zeroExtend ρ size) := by
  apply reads
  exact SimSender.runFrom_readPairs (SenderDecisionReads.answers (unpack g.lookup sid)) fin Y


omit [DecidableEq Sid] in
theorem simBind (sid : Sid) (p : P.Packet) :
    ProbOracleComp.simulate (SenderRuntime.interpret sid) (FS.KeyMemory.bindRead p) = SenderRuntime.readBind sid p := by
  unfold FS.KeyMemory.bindRead
  erw [ProbOracleComp.simulate_query]
  rfl

omit [DecidableEq Sid] in
theorem simChallenge (sid : Sid) (p : FS.Digests P) :
    ProbOracleComp.simulate (SenderRuntime.interpret sid) (FS.KeyMemory.challengeRead p) = SenderRuntime.readChallenge sid p := by
  unfold FS.KeyMemory.challengeRead
  erw [ProbOracleComp.simulate_query]
  rfl

variable [Nonempty P.OutSeed]

theorem draw_eval (sid : Sid) (κ : ℕ) (e : Empty ↪ V) (ot : BatchState P)
    (g : SetupState P Sid) (ρ : OuterDevice (V := V) (Ref := Ref)) (s : Memory P)
    (cfg : SimConfig P) (d : BitVec P.wb) (f : P.Flight4) :
    eval sid κ e (ProbOracleComp.simulate (SenderRuntime.interpret sid) (FS.SenderReads.drawQ
      (fun _ => none) cfg d (Function.curry s.k) f)) ot g (zeroExtend ρ size) =
      (FS.SenderReads.drawAt (SenderActivations.privateState (unpack g.lookup sid) s) cfg d f).eval.map
        (fun r => ((r,ot,g),zeroExtend ρ size)) := by
  unfold FS.SenderReads.drawQ FS.SenderReads.drawAt
  simp only [ProbOracleComp.simulate_bind,ProbOracleComp.simulate_sample,ProbComp.eval_bind,PMF.map_bind]
  erw [eval_bind,eval_sample,PMF.bind_map]
  apply congrArg (PMF.bind _)
  funext ab
  dsimp only [Function.comp_apply]
  erw [eval_bind,eval_sample,PMF.bind_map]
  apply congrArg (PMF.bind _)
  funext b
  dsimp only [Function.comp_apply]
  erw [eval_bind,simBind,eval_bindDigest,PMF.pure_bind]
  dsimp only
  erw [eval_bind,simChallenge,eval_challenge,PMF.pure_bind]
  dsimp only
  erw [eval_bind,data_eval,PMF.pure_bind]
  dsimp only [SenderActivations.privateState]
  split
  · simp only [ProbOracleComp.simulate_bind,ProbOracleComp.simulate_pure,ProbOracleComp.simulate_sample,
      ProbComp.eval_bind,ProbComp.eval_pure,PMF.map_bind,PMF.pure_map]
    erw [eval_bind,eval_sample,PMF.bind_map]
    apply congrArg (PMF.bind _)
    funext u
    dsimp only [Function.comp_apply]
    exact eval_pure _ _ _ _ _ _ _
  · simp only [ProbOracleComp.simulate_pure,ProbComp.eval_pure,PMF.pure_map]
    exact eval_pure _ _ _ _ _ _ _


theorem recv_eval (sid : Sid) (κ : ℕ) (e : Empty ↪ V) (g : SetupState P Sid) (ρ : OuterDevice (V := V) (Ref := Ref))
    (cfg : SimConfig P) (s : Memory P) (ot : BatchState P) (m : FS.Message P) :
    eval sid κ e (SenderRuntime.recv sid cfg s m) ot g (zeroExtend ρ size) =
      (SenderRecvLaw.recv cfg (unpack g.lookup sid) s ot m).eval.map (fun (r,b) => ((r,b,g),zeroExtend ρ size)) := by
  cases hp : s.phase <;> cases m <;>
    simp only [SenderRuntime.recv,SenderRecvLaw.recv,hp,eval_pure,ProbComp.eval_pure,PMF.pure_map]
  · rename_i d f
    erw [eval_bind,eval_ideal,PMF.pure_bind]
    dsimp only
    change eval sid κ e (if ot.receiverChoice.isSome then _ else _) ot g _ = _
    split
    · erw [eval_bind,draw_eval,PMF.bind_map]
      simp only [ProbComp.eval_bind,ProbComp.eval_pure,PMF.map_bind,PMF.pure_map]
      apply congrArg (PMF.bind _)
      funext r
      cases r with
      | none =>
        dsimp only [Function.comp_apply]
        erw [eval_bind,eval_ideal,PMF.pure_bind]
        exact eval_pure _ _ _ _ _ _ _
      | some v =>
        rcases v with ⟨ab,fin⟩
        exact eval_pure _ _ _ _ _ _ _
    · simp only [ProbComp.eval_pure,PMF.pure_map]
      exact eval_pure sid κ e _ _ _ _
  · rename_i fin Y
    erw [eval_bind,payload_eval,PMF.pure_bind]
    dsimp only
    erw [eval_bind,eval_ideal,PMF.pure_bind]
    dsimp only
    erw [eval_bind,eval_ideal,PMF.pure_bind]
    exact eval_pure _ _ _ _ _ _ _


omit [Nonempty P.OutSeed] in
theorem first_eval (s : Sid) (k : ℕ) (e : Empty ↪ V) (ot : BatchState P)
    (g : SetupState P Sid) (ρ : OuterDevice (V := V) (Ref := Ref)) (m : Memory P) :
    let f := firstFlight m.n
    let keys := Sender.SimS.honestKeys (unpack g.lookup s).main m.k
    let post := (g.program (.component (⟨s, none⟩ : Position Sid 2)) (write f (firstPads m.n) keys)).2
    let msg := some (FS.Message.keys f)
    eval s k e (SenderRuntime.first s m) ot g (zeroExtend ρ size) =
      PMF.pure (((msg, {m with phase := .checking ((unpack post.lookup s).first f), fromReceiver := msg}), ot, post), zeroExtend ρ size) := by
  dsimp only
  unfold SenderRuntime.first
  rw [eval_bind, setupKeys_eval, PMF.pure_bind]
  dsimp only
  erw [eval_bind, eval_install, PMF.pure_bind]
  simp only [ite_true]
  erw [eval_bind, eval_firstDigest, PMF.pure_bind]
  exact eval_pure _ _ _ _ _ _ _

def kernel (s : Sid) (cfg : SimConfig P) (q : Schedule P) (m : Memory P)
    (ot : BatchState P) (g : SetupState P Sid) :
    PMF ((Option (FS.Message P) × Memory P) × BatchState P × SetupState P Sid) :=
  let recv := fun m msg =>
    (SenderRecvLaw.recv cfg (unpack g.lookup s) m ot msg).eval.map fun (r, ot') => (r, ot', g)
  match q with
  | .read i => PMF.pure ((if i = 0 then m.fromSender else m.fromReceiver, m), ot, g)
  | .inject i msg => if i = 0 then recv {m with fromSender := some msg} msg else PMF.pure ((none,m),ot,g)
  | .deliver i =>
    if i = 1 then match m.phase, m.fromSender with
    | .start, _ =>
      let f := firstFlight m.n
      let keys := Sender.SimS.honestKeys (unpack g.lookup s).main m.k
      let post := (g.program (.component (⟨s, none⟩ : Position Sid 2)) (write f (firstPads m.n) keys)).2
      let msg := some (FS.Message.keys f)
      PMF.pure ((msg,{m with phase := .checking ((unpack post.lookup s).first f), fromReceiver := msg}),ot,post)
    | _, some msg => recv m msg
    | _, none => PMF.pure ((none,m),ot,g)
    else PMF.pure ((none,m),ot,g)

/-- The actual native sender runtime has the finite scheduling kernel on the
effective current table. The shared resource may contain any foreign writes. -/
theorem eval_step (s : Sid) (k : ℕ) (e : Empty ↪ V) (cfg : SimConfig P) (q : Schedule P)
    (m : Memory P) (ot : BatchState P) (g : SetupState P Sid) (ρ : OuterDevice (V := V) (Ref := Ref)) :
    eval s k e (SenderRuntime.step s cfg q m) ot g (zeroExtend ρ size) =
      (kernel s cfg q m ot g).map (fun r => (r, zeroExtend ρ size)) := by
  cases q with
  | read => simp [SenderRuntime.step, kernel, eval_pure]
  | inject i msg =>
    by_cases hi : i = 0
    · simpa [SenderRuntime.step, kernel, hi, PMF.map_comp, Function.comp_def] using
        recv_eval s k e g ρ cfg {m with fromSender := some msg} ot msg
    · simp [SenderRuntime.step, kernel, hi, eval_pure]
  | deliver i =>
    by_cases hi : i = 1
    · cases hp : m.phase <;> cases hm : m.fromSender <;>
        simp only [SenderRuntime.step, kernel, hi, ite_true, hp, hm, PMF.map_comp, PMF.pure_map,
          Function.comp_def] <;>
        first
        | simpa only [hm] using first_eval s k e ot g ρ m
        | exact recv_eval s k e g ρ cfg m ot _
        | exact eval_pure s k e _ ot g _
    · simp [SenderRuntime.step, kernel, hi, eval_pure]

/-- Exact closed network transition of the native scoped ideal endpoint. -/
theorem closedSchedule (s : Sid) (keyS : ProbComp P.KeyCoins) (cfg : SimConfig P)
    (k : ℕ) (q : Schedule P) (e : Empty ↪ V)
    (m : Memory P) (ot : BatchState P) (g : SetupState P Sid) (ρ : OuterDevice (V := V) (Ref := Ref)) :
    QMachine.closedCall (stock s keyS cfg k) V Ref (.inr ⟨.inl (.inr (.inr q)), e⟩)
      (((m,ot),g), zeroExtend ρ size) =
    (kernel s cfg q m ot g).map
      (fun ((v,m'),ot',g') => (Sum.inr v, ((m',ot'),g'), zeroExtend ρ size)) := by
  unfold QMachine.closedCall
  erw [stock_host s keyS cfg k q e m ot g, ProbOracleComp.runWith_map, PMF.map_comp]
  change (eval s k e (SenderRuntime.step s cfg q m) ot g (zeroExtend ρ size)).map _ = _
  rw [eval_step, PMF.map_comp]
  rfl


end QromOT.BatchOT.Global.AuthSender
